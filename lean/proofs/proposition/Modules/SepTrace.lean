import SepGeometry

open scoped BigOperators ComplexOrder Kronecker Pointwise

namespace TwoA5D

abbrev Local := Matrix (Fin 2) (Fin 2) ℂ
abbrev Bipartite := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def IsLocalDensity (ρ : Local) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The (Z,X) projection of the local Bloch vector. -/
def blochProjection (ρ : Local) : ℝ × ℝ :=
  ((ρ 0 0).re - (ρ 1 1).re, (ρ 0 1).re + (ρ 1 0).re)

private theorem hermitian_diagonal_im {ρ : Local} (h : ρ.IsHermitian) (i : Fin 2) :
    (ρ i i).im = 0 := by
  have hh := congrArg Complex.im (h.apply i i)
  rw [Complex.star_def, Complex.conj_im] at hh
  linarith

theorem blochProjection_mem_disk {ρ : Local} (hρ : IsLocalDensity ρ) :
    blochProjection ρ ∈ planeDisk := by
  have htrace := congrArg Complex.re hρ.2
  rw [Matrix.trace_fin_two, Complex.add_re, Complex.one_re] at htrace
  have hre := congrArg Complex.re (hρ.1.isHermitian.apply 1 0)
  rw [Complex.star_def, Complex.conj_re] at hre
  have him := congrArg Complex.im (hρ.1.isHermitian.apply 1 0)
  rw [Complex.star_def, Complex.conj_im] at him
  have hdet := (Complex.nonneg_iff.mp hρ.1.det_nonneg).1
  rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, Complex.mul_re,
    hermitian_diagonal_im hρ.1.isHermitian 0, zero_mul, sub_zero, ← hre, ← him] at hdet
  change ((ρ 0 0).re-(ρ 1 1).re)^2 + ((ρ 0 1).re+(ρ 1 0).re)^2 ≤ 1
  rw [← hre]
  nlinarith only [hdet, congrArg (fun t : ℝ => t^2) htrace, sq_nonneg (ρ 0 1).im]

/-- Each point of the projected Bloch disk has a real symmetric density matrix. -/
noncomputable def densityOfPlane (x : ℝ × ℝ) : Local :=
  !![↑((1+x.1)/2), ↑(x.2/2); ↑(x.2/2), ↑((1-x.1)/2)]

theorem blochProjection_densityOfPlane (x : ℝ × ℝ) :
    blochProjection (densityOfPlane x) = x := by
  apply Prod.ext
  · simp [blochProjection, densityOfPlane]
    ring
  · simp [blochProjection, densityOfPlane]

theorem densityOfPlane_isLocalDensity {x : ℝ × ℝ} (hx : x ∈ planeDisk) :
    IsLocalDensity (densityOfPlane x) := by
  let ρ := densityOfPlane x
  change ρ.PosSemidef ∧ ρ.trace = 1
  have hh : ρ.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ρ, densityOfPlane]
  have htrace : ρ.trace = 1 := by
    apply Complex.ext
    · simp [ρ, densityOfPlane, Matrix.trace_fin_two_of]
      ring
    · simp [ρ, densityOfPlane, Matrix.trace_fin_two_of]
  have hdet : 0 ≤ ρ.det.re := by
    simp [ρ, densityOfPlane, Matrix.det_fin_two_of, Complex.mul_re]
    change x.1 ^ 2 + x.2 ^ 2 ≤ 1 at hx
    nlinarith only [hx]
  refine ⟨hh.posSemidef_iff_eigenvalues_nonneg.mpr ?_, htrace⟩
  have hsum := congrArg Complex.re (hh.trace_eq_sum_eigenvalues.symm.trans htrace)
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.one_re] at hsum
  change hh.eigenvalues 0 + hh.eigenvalues 1 = 1 at hsum
  have hprod := congrArg Complex.re hh.det_eq_prod_eigenvalues
  simp only [Fin.prod_univ_two, Complex.mul_re] at hprod
  change ρ.det.re = hh.eigenvalues 0 * hh.eigenvalues 1 - 0*0 at hprod
  have hp : 0 ≤ hh.eigenvalues 0 * hh.eigenvalues 1 := by linarith only [hprod,hdet]
  intro i
  fin_cases i
  · change 0 ≤ hh.eigenvalues 0
    by_contra! hn
    have hp' := mul_neg_of_neg_of_pos hn (show 0 < hh.eigenvalues 1 by linarith)
    linarith only [hp,hp']
  · change 0 ≤ hh.eigenvalues 1
    by_contra! hn
    have hp' := mul_neg_of_pos_of_neg (show 0 < hh.eigenvalues 0 by linarith) hn
    linarith only [hp,hp']

/-- Boundary points of the disk come from normalized pure qubit states. -/
theorem pure_density_of_circlePoint (t : ℝ) :
    ∃ v : Fin 2 → ℂ, (∑ i, Complex.normSq (v i)) = 1 ∧
      densityOfPlane (circlePoint t) = Matrix.vecMulVec v (star v) := by
  let c := Real.cos (t/2)
  let s := Real.sin (t/2)
  let v : Fin 2 → ℂ := ![(c : ℂ), (s : ℂ)]
  have hsum : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq _
  have hc : Real.cos t = 2*c^2-1 := by
    convert Real.cos_two_mul (t/2) using 2
    ring
  have hs : Real.sin t = 2*s*c := by
    convert Real.sin_two_mul (t/2) using 2
    ring
  refine ⟨v, ?_, ?_⟩
  · simp only [v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.normSq_ofReal]
    nlinarith only [hsum]
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [densityOfPlane, circlePoint, Matrix.vecMulVec_apply, v, hc, hs, pow_two,
        Complex.mul_re] <;>
      nlinarith only [hsum]

/-- The local observable (cos(a)Z+sin(a)X). -/
noncomputable def pauliPlane (a : ℝ) : Local :=
  !![(Real.cos a : ℂ), (Real.sin a : ℂ);
    (Real.sin a : ℂ), (-Real.cos a : ℂ)]

theorem trace_pauliPlane {ρ : Local} (hρ : ρ.IsHermitian) (a : ℝ) :
    (ρ * pauliPlane a).trace = (planeExpectation a (blochProjection ρ) : ℂ) := by
  have him := congrArg Complex.im (hρ.apply 1 0)
  rw [Complex.star_def, Complex.conj_im] at him
  apply Complex.ext
  · simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pauliPlane,
      planeExpectation, blochProjection, Complex.mul_re]
    ring
  · simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pauliPlane,
      Complex.mul_im, hermitian_diagonal_im hρ 0, hermitian_diagonal_im hρ 1, ← him]

theorem trace_product_pauliPlane {ρ σ : Local} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (a b : ℝ) :
    (((ρ ⊗ₖ σ) * (pauliPlane a ⊗ₖ pauliPlane b)).trace).re =
      planeExpectation a (blochProjection ρ) * planeExpectation b (blochProjection σ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_pauliPlane hρ, trace_pauliPlane hσ]
  simp

/-- Finite separable ensembles, in the same normalization as the frozen target. -/
def IsSeparable (ρ : Bipartite) : Prop :=
  ∃ (n : ℕ) (weights : Fin n → ℝ) (left right : Fin n → Local),
    (∀ j, 0 ≤ weights j ∧ IsLocalDensity (left j) ∧ IsLocalDensity (right j)) ∧
    (∑ j, weights j) = 1 ∧
    ρ = ∑ j, Complex.ofReal (weights j) • (left j ⊗ₖ right j)

/-- The two normalized tensor-product observables. -/
noncomputable def pauliProductPair (α β : ℝ) : Fin 2 → Bipartite :=
  ![pauliPlane 0 ⊗ₖ pauliPlane 0, pauliPlane α ⊗ₖ pauliPlane β]

noncomputable def jointCoordinates (A : Fin 2 → Bipartite) : Bipartite →ₗ[ℝ] ℝ × ℝ where
  toFun ρ := ((ρ * A 0).trace.re, (ρ * A 1).trace.re)
  map_add' ρ σ := by simp [add_mul, Matrix.trace_add, Complex.add_re]
  map_smul' r ρ := by
    apply Prod.ext <;> simp [Matrix.trace_smul, Complex.real_smul]

theorem jointCoordinates_product {ρ σ : Local} (hρ : IsLocalDensity ρ)
    (hσ : IsLocalDensity σ) (α β : ℝ) :
    jointCoordinates (pauliProductPair α β) (ρ ⊗ₖ σ) =
      productCoordinates α β (blochProjection ρ) (blochProjection σ) := by
  apply Prod.ext
  · change (((ρ ⊗ₖ σ) * (pauliPlane 0 ⊗ₖ pauliPlane 0)).trace).re = _
    rw [trace_product_pauliPlane hρ.1.isHermitian hσ.1.isHermitian]
    simp [planeExpectation, productCoordinates]
  · exact trace_product_pauliPlane hρ.1.isHermitian hσ.1.isHermitian α β

/-- The joint range of finite separable ensembles in the two expectation
coordinates is the Minkowski mean of the two filled ellipses. -/
theorem sepJointRange_pauliProductPair (α β : ℝ) :
    (jointCoordinates (pauliProductPair α β)) '' {ρ | IsSeparable ρ} =
      (1/2 : ℝ) • (ellipse (α+β) + ellipse (α-β)) := by
  rw [← convexHull_diskProductRange α β]
  apply Set.Subset.antisymm
  · rintro z ⟨ρ, ⟨n,w,L,R,hw,hsum,rfl⟩, rfl⟩
    refine mem_convexHull_of_exists_fintype w
      (fun j => jointCoordinates (pauliProductPair α β) (L j ⊗ₖ R j))
      (fun j => (hw j).1) hsum ?_ ?_
    · intro j
      exact ⟨blochProjection (L j), blochProjection_mem_disk (hw j).2.1,
        blochProjection (R j), blochProjection_mem_disk (hw j).2.2,
        (jointCoordinates_product (hw j).2.1 (hw j).2.2 α β).symm⟩
    · rw [map_sum]
      congr 1
      funext j
      rw [Complex.coe_smul, map_smul]
  · intro z hz
    obtain ⟨ι, inst, w, v, hw, hsum, hv, hvz⟩ := mem_convexHull_iff_exists_fintype.mp hz
    choose x hx y hy hxy using hv
    let e := (Fintype.equivFin ι).symm
    let L := fun j => densityOfPlane (x (e j))
    let R := fun j => densityOfPlane (y (e j))
    let ρ : Bipartite := ∑ j, Complex.ofReal (w (e j)) • (L j ⊗ₖ R j)
    have hL (j) : IsLocalDensity (L j) := densityOfPlane_isLocalDensity (hx (e j))
    have hR (j) : IsLocalDensity (R j) := densityOfPlane_isLocalDensity (hy (e j))
    refine ⟨ρ, ⟨_,fun j => w (e j),L,R,fun j => ⟨hw (e j),hL j,hR j⟩,
      (e.sum_comp w).trans hsum,rfl⟩, ?_⟩
    dsimp only [ρ]
    rw [map_sum]
    calc
      _ = ∑ j, w (e j) • v (e j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.coe_smul, map_smul, jointCoordinates_product (hL j) (hR j) α β]
        dsimp only [L, R]
        rw [blochProjection_densityOfPlane, blochProjection_densityOfPlane, hxy]
      _ = ∑ i, w i • v i := e.sum_comp fun i => w i • v i
      _ = z := hvz

/-- Coordinate equivalence from the plane to the target's function space. -/
def pairToFinTwo : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv p := by simp
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' s p := by funext i; fin_cases i <;> rfl

theorem sepJointRange_pauliProductPair_exact (α β : ℝ) :
    {x : Fin 2 → ℝ | ∃ ρ, IsSeparable ρ ∧
      x = (fun i => (ρ * pauliProductPair α β i).trace.re)} =
      pairToFinTwo '' ((1/2 : ℝ) • (ellipse (α+β) + ellipse (α-β))) := by
  rw [← sepJointRange_pauliProductPair α β, Set.image_image]
  ext x
  have h (ρ : Bipartite) :
      pairToFinTwo (jointCoordinates (pauliProductPair α β) ρ) =
        (fun i => (ρ * pauliProductPair α β i).trace.re) := by
    funext i
    fin_cases i <;> rfl
  simp only [Set.mem_ofPred_eq, Set.mem_image, h]
  exact exists_congr fun ρ => and_congr_right fun _ => eq_comm

end TwoA5D
