import BlockRanges

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

namespace TwoQubitRange

/-- The columns, indexed by (within-sector index, sector), are the Bell vectors
    before normalization. -/
def bellRaw : TwoQubit := Matrix.of fun (r c : Fin 2 × Fin 2) =>
  if c.1 = 0 then
    if r.1 = r.2 then
      if r.1 = 0 ∨ c.2 = 0 then 1 else -1
    else 0
  else if r.1 = r.2 then 0
    else if r.1 = 0 ∧ c.2 = 0 then -1 else 1

private theorem bellRaw_orthogonal :
    bellRawᴴ * bellRaw = (2 : ℂ) • (1 : TwoQubit) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellRaw, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]

private theorem bellRaw_zz :
    (pauliZ ⊗ₖ pauliZ) * bellRaw = bellRaw * Matrix.blockDiagonal (fun _ : Fin 2 => pauliZ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellRaw, pauliZ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.blockDiagonal_apply]

private theorem bellRaw_xx :
    (pauliX ⊗ₖ pauliX) * bellRaw =
      bellRaw * Matrix.blockDiagonal (fun k : Fin 2 => if k = 0 then pauliZ else -pauliZ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellRaw, pauliZ, pauliX, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.blockDiagonal_apply]

private theorem bellRaw_zx :
    (pauliZ ⊗ₖ pauliX) * bellRaw =
      bellRaw * Matrix.blockDiagonal (fun k : Fin 2 => if k = 0 then -pauliX else pauliX) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellRaw, pauliZ, pauliX, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.blockDiagonal_apply]

private theorem bellRaw_xz :
    (pauliX ⊗ₖ pauliZ) * bellRaw = bellRaw * Matrix.blockDiagonal (fun _ : Fin 2 => pauliX) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellRaw, pauliZ, pauliX, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.blockDiagonal_apply]

noncomputable def bell : TwoQubit := ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • bellRaw

theorem bell_unitary : bellᴴ * bell = 1 ∧ bell * bellᴴ = 1 := by
  let c : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
  have hs : c ^ 2 = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hstar : star c = c := by simp [c]
  have h : bellᴴ * bell = 1 := by
    change (c • bellRaw)ᴴ * (c • bellRaw) = 1
    simp only [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, bellRaw_orthogonal]
    rw [← mul_assoc c c, ← pow_two, hs]
    norm_num
  exact ⟨h, mul_eq_one_comm.mp h⟩

theorem planePauli_eq_smul (c s : ℝ) : planePauli c s = (c : ℂ) • pauliZ + (s : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planePauli, pauliZ, pauliX]

private theorem bellRaw_plane (a d b e : ℝ) :
    (planePauli a d ⊗ₖ planePauli b e) * bellRaw =
      bellRaw * Matrix.blockDiagonal (fun k : Fin 2 =>
        if k = 0 then planePauli (a*b + d*e) (d*b-a*e)
        else planePauli (a*b - d*e) (d*b+a*e)) := by
  have h : Matrix.blockDiagonal (fun k : Fin 2 =>
        if k = 0 then planePauli (a*b + d*e) (d*b-a*e)
        else planePauli (a*b - d*e) (d*b+a*e)) =
      ((a*b : ℝ) : ℂ) • Matrix.blockDiagonal (fun _ : Fin 2 => pauliZ) +
      ((a*e : ℝ) : ℂ) • Matrix.blockDiagonal (fun k : Fin 2 => if k = 0 then -pauliX else pauliX) +
      (((d*b : ℝ) : ℂ) • Matrix.blockDiagonal (fun _ : Fin 2 => pauliX) +
      ((d*e : ℝ) : ℂ) • Matrix.blockDiagonal (fun k : Fin 2 => if k = 0 then pauliZ else -pauliZ)) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hkl : k = l
    · subst l
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.blockDiagonal_apply, planePauli, pauliZ, pauliX] <;> ring
    · simp [Matrix.blockDiagonal_apply, hkl]
  rw [h, planePauli_eq_smul, planePauli_eq_smul, add_kronecker,
    kronecker_add, kronecker_add]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, add_mul,
    Matrix.smul_mul, mul_add, Matrix.mul_smul, bellRaw_zz, bellRaw_zx, bellRaw_xz, bellRaw_xx,
    Complex.ofReal_mul]
  simp only [mul_comm (↑b : ℂ) (↑a : ℂ), mul_comm (↑e : ℂ) (↑a : ℂ),
    mul_comm (↑b : ℂ) (↑d : ℂ), mul_comm (↑e : ℂ) (↑d : ℂ)]

noncomputable def productPair (α β : ℝ) : Fin 2 → TwoQubit :=
  ![pauliZ ⊗ₖ pauliZ, planePauli (Real.cos α) (Real.sin α) ⊗ₖ planePauli (Real.cos β) (Real.sin β)]

noncomputable def sectorPair (α β : ℝ) (k : Fin 2) : Fin 2 → Qubit :=
  let θ := if k = 0 then α - β else α + β
  ![pauliZ, planePauli (Real.cos θ) (Real.sin θ)]

theorem bell_intertwines (α β : ℝ) (i : Fin 2) :
    productPair α β i * bell =
      bell * Matrix.blockDiagonal (fun k => sectorPair α β k i) := by
  simp only [bell, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  fin_cases i
  · exact bellRaw_zz
  · change (planePauli (Real.cos α) (Real.sin α) ⊗ₖ planePauli (Real.cos β) (Real.sin β)) *
      bellRaw = bellRaw * Matrix.blockDiagonal (fun k => sectorPair α β k 1)
    rw [bellRaw_plane]
    congr 2
    funext k
    fin_cases k
    · simp [sectorPair, Real.cos_sub, Real.sin_sub, mul_comm]
    · simp [sectorPair, Real.cos_add, Real.sin_add, mul_comm]

theorem jointRange_unitary_congruence {U : TwoQubit}
    (h₁ : Uᴴ * U = 1) (h₂ : U * Uᴴ = 1) (A : Fin 2 → TwoQubit) :
    jointRange (fun i => Uᴴ * A i * U) = jointRange A := by
  have push {ρ : TwoQubit} (hρ : ρ ∈ density) : U * ρ * Uᴴ ∈ density := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
    rw [Matrix.trace_mul_cycle, h₁, one_mul, hρ.2]
  have pull {ρ : TwoQubit} (hρ : ρ ∈ density) : Uᴴ * ρ * U ∈ density := by
    refine ⟨hρ.1.conjTranspose_mul_mul_same _, ?_⟩
    rw [Matrix.trace_mul_cycle, h₂, one_mul, hρ.2]
  have trace_eq (ρ O : TwoQubit) : (ρ * (Uᴴ * O * U)).trace = ((U * ρ * Uᴴ) * O).trace := by
    rw [← Matrix.mul_assoc ρ, Matrix.trace_mul_cycle]
    simp only [mul_assoc]
  ext x
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨U * ρ * Uᴴ, push hρ, ?_⟩
    funext i
    exact congrArg Complex.re (trace_eq ρ (A i))
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨Uᴴ * ρ * U, pull hρ, ?_⟩
    funext i
    change (ρ * A i).trace.re = ((Uᴴ * ρ * U) * (Uᴴ * A i * U)).trace.re
    have back : U * (Uᴴ * ρ * U) * Uᴴ = ρ := by
      calc
        _ = (U * Uᴴ) * ρ * (U * Uᴴ) := by simp only [mul_assoc]
        _ = _ := by rw [h₂, one_mul, mul_one]
    rw [trace_eq, back]

/-- Appendix F range identity, including both degenerate ellipses. -/
theorem jointRange_productPair (α β : ℝ) :
    jointRange (productPair α β) =
      convexHull ℝ (ellipse (Real.cos (α-β)) (Real.sin (α-β)) ∪
        ellipse (Real.cos (α+β)) (Real.sin (α+β))) := by
  obtain ⟨hu, huv⟩ := bell_unitary
  have hconj (i : Fin 2) : bellᴴ * productPair α β i * bell =
      Matrix.blockDiagonal (fun k => sectorPair α β k i) := by
    rw [Matrix.mul_assoc, bell_intertwines, ← Matrix.mul_assoc, hu, one_mul]
  rw [← jointRange_unitary_congruence hu huv (productPair α β)]
  simp only [hconj]
  rw [jointRange_blockDiagonal]
  congr 2
  · simpa [sectorPair] using jointRange_pauli_ellipse (Real.cos (α-β)) (Real.sin (α-β))
  · simpa [sectorPair] using jointRange_pauli_ellipse (Real.cos (α+β)) (Real.sin (α+β))

end TwoQubitRange
