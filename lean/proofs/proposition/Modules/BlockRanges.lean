import Ellipse2

open Matrix
open scoped MatrixOrder ComplexOrder

namespace TwoQubitRange

def diagonalBlock (M : TwoQubit) (k : Fin 2) : Qubit :=
  M.submatrix (fun i => (i, k)) (fun j => (j, k))

theorem diagonalBlock_psd {M : TwoQubit} (hM : M.PosSemidef) (k : Fin 2) :
    (diagonalBlock M k).PosSemidef := hM.submatrix _

theorem trace_diagonalBlock (M : TwoQubit) :
    (diagonalBlock M 0).trace + (diagonalBlock M 1).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, diagonalBlock, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  abel

theorem trace_mul_blockDiagonal (ρ : TwoQubit) (A : Fin 2 → Qubit) :
    (ρ * Matrix.blockDiagonal A).trace = ∑ k, (diagonalBlock ρ k * A k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.blockDiagonal_apply, diagonalBlock, Matrix.submatrix_apply, Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_comm

theorem blockDiagonal_psd (M : Fin 2 → Qubit) (hM : ∀ k, (M k).PosSemidef) :
    (Matrix.blockDiagonal M).PosSemidef := by
  choose R hR using fun k => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hM k).nonneg
  have h : M = fun k => (R k).conjTranspose * R k := by
    funext k
    simpa only [Matrix.star_eq_conjTranspose] using hR k
  rw [h, Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem trace_eq_ofReal_of_psd {M : Qubit} (hM : M.PosSemidef) :
    M.trace = (M.trace.re : ℂ) :=
  Complex.ext rfl (by simpa using hM.trace_nonneg.2.symm)

private theorem exists_density_scale {M : Qubit} (hM : M.PosSemidef) :
    ∃ σ ∈ density, M = (M.trace.re : ℂ) • σ := by
  have ht := trace_eq_ofReal_of_psd hM
  by_cases hz : M.trace.re = 0
  · have hzero : M = 0 := hM.trace_eq_zero_iff.mp (by simpa [hz] using ht)
    let c : ℂ := ((1 / 2 : ℝ) : ℂ)
    have hc : (0 : ℂ) ≤ c := by
      change (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ)
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine ⟨c • (1 : Qubit), ⟨Matrix.PosSemidef.one.smul hc, ?_⟩, ?_⟩
    · norm_num [c, Matrix.trace_smul, Matrix.trace_one]
    · rw [hz, Complex.ofReal_zero, zero_smul, hzero]
  · have hi : (0 : ℝ) ≤ (M.trace.re)⁻¹ := inv_nonneg.mpr hM.trace_nonneg.1
    have hc : (0 : ℂ) ≤ ((M.trace.re)⁻¹ : ℝ) := by exact_mod_cast hi
    have hcast : (M.trace.re : ℂ) ≠ 0 := by exact_mod_cast hz
    refine ⟨(↑((M.trace.re)⁻¹ : ℝ) : ℂ) • M, ⟨hM.smul hc, ?_⟩, ?_⟩
    · rw [Matrix.trace_smul, smul_eq_mul, Complex.ofReal_inv]
      calc
        _ = (M.trace.re : ℂ)⁻¹ * (M.trace.re : ℂ) := congrArg (fun z : ℂ => (M.trace.re : ℂ)⁻¹ * z) ht
        _ = 1 := inv_mul_cancel₀ hcast
    · change M = (M.trace.re : ℂ) • ((↑((M.trace.re)⁻¹) : ℂ) • M)
      rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hcast, one_smul]

private theorem jointRange_convex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Matrix ι ι ℂ) : Convex ℝ (jointRange A) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨ρ, hρ, rfl⟩ := hx
  obtain ⟨σ, hσ, rfl⟩ := hy
  have hp : ((a : ℂ) • ρ + (b : ℂ) • σ).PosSemidef :=
    (hρ.1.smul (show (0 : ℂ) ≤ a by exact_mod_cast ha)).add
      (hσ.1.smul (show (0 : ℂ) ≤ b by exact_mod_cast hb))
  refine ⟨(a : ℂ) • ρ + (b : ℂ) • σ, ⟨hp, ?_⟩, ?_⟩
  · simp only [Matrix.trace_add, Matrix.trace_smul, hρ.2, hσ.2, smul_eq_mul,
      mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · funext i
    simp [expectation, add_mul, Matrix.trace_add, Matrix.trace_smul, Complex.mul_re]

theorem jointRange_blockDiagonal (A : Fin 2 → Fin 2 → Qubit) :
    jointRange (fun i => Matrix.blockDiagonal (fun k => A k i)) =
      convexHull ℝ (jointRange (A 0) ∪ jointRange (A 1)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨ρ, hρ, rfl⟩
    let M := diagonalBlock ρ
    have hM : ∀ k, (M k).PosSemidef := diagonalBlock_psd hρ.1
    let t : Fin 2 → ℝ := fun k => (M k).trace.re
    have ht : t 0 + t 1 = 1 := by
      have z := congrArg Complex.re ((trace_diagonalBlock ρ).trans hρ.2)
      simpa only [Complex.add_re, Complex.one_re] using z
    obtain ⟨σ₀, hσ₀, hM0⟩ := exists_density_scale (hM 0)
    obtain ⟨σ₁, hσ₁, hM1⟩ := exists_density_scale (hM 1)
    have hM0' : M 0 = (t 0 : ℂ) • σ₀ := hM0
    have hM1' : M 1 = (t 1 : ℂ) • σ₁ := hM1
    have hz0 : expectation σ₀ (A 0) ∈ jointRange (A 0) := ⟨σ₀, hσ₀, rfl⟩
    have hz1 : expectation σ₁ (A 1) ∈ jointRange (A 1) := ⟨σ₁, hσ₁, rfl⟩
    have he : expectation ρ (fun i => Matrix.blockDiagonal (fun k => A k i)) =
        t 0 • expectation σ₀ (A 0) + t 1 • expectation σ₁ (A 1) := by
      funext i
      change (ρ * Matrix.blockDiagonal (fun k => A k i)).trace.re = _
      rw [trace_mul_blockDiagonal, Fin.sum_univ_two]
      change ((M 0 * A 0 i).trace + (M 1 * A 1 i).trace).re = _
      simp [hM0', hM1', expectation, Complex.mul_re]
    rw [he]
    have h0 : expectation σ₀ (A 0) ∈ convexHull ℝ (jointRange (A 0) ∪ jointRange (A 1)) :=
      subset_convexHull ℝ _ (Set.mem_union_left _ hz0)
    have h1 : expectation σ₁ (A 1) ∈ convexHull ℝ (jointRange (A 0) ∪ jointRange (A 1)) :=
      subset_convexHull ℝ _ (Set.mem_union_right _ hz1)
    exact (convex_convexHull ℝ _) h0 h1 (hM 0).trace_nonneg.1 (hM 1).trace_nonneg.1 ht
  · apply convexHull_min _ (jointRange_convex _)
    have hsupport (k : Fin 2) :
        jointRange (A k) ⊆ jointRange (fun i => Matrix.blockDiagonal (fun j => A j i)) := by
      rintro x ⟨ρ, hρ, rfl⟩
      let M : Fin 2 → Qubit := fun j => if j = k then ρ else 0
      have hM (j : Fin 2) : (M j).PosSemidef := by
        by_cases hj : j = k
        · simpa only [M, ite_eq_left hj] using hρ.1
        · simpa only [M, ite_eq_right hj] using (Matrix.PosSemidef.zero (n := Fin 2) (R := ℂ))
      refine ⟨Matrix.blockDiagonal M, ⟨blockDiagonal_psd M hM, ?_⟩, ?_⟩
      · rw [Matrix.trace_blockDiagonal]
        simp [M, apply_ite, hρ.2]
      · funext i
        change (ρ * A k i).trace.re = (Matrix.blockDiagonal M *
          Matrix.blockDiagonal (fun j => A j i)).trace.re
        rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]
        simp [M, ite_mul, apply_ite]
    exact Set.union_subset (hsupport 0) (hsupport 1)

end TwoQubitRange
