import Mathlib

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix

namespace Heca.TwoQubit

abbrev Local := Matrix (Fin 2) (Fin 2) ℂ
abbrev Bipartite := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev Plane := Fin 2 → ℝ

def isLocalDensity (ρ : Local) : Prop := ρ.PosSemidef ∧ ρ.trace = 1
def density : Set Bipartite := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

def separable : Set Bipartite :=
  {ρ | ∃ (n : ℕ) (weights : Fin n → ℝ) (left right : Fin n → Local),
    (∀ j, 0 ≤ weights j ∧ isLocalDensity (left j) ∧ isLocalDensity (right j)) ∧
    (∑ j, weights j) = 1 ∧
    ρ = ∑ j, Complex.ofReal (weights j) • (left j ⊗ₖ right j)}

def isLocallyTracelessProduct (A : Bipartite) : Prop :=
  ∃ B C : Local, B.IsHermitian ∧ C.IsHermitian ∧ B.trace = 0 ∧ C.trace = 0 ∧
    A = B ⊗ₖ C

def jointRange (states : Set Bipartite) (A : Fin 2 → Bipartite) : Set Plane :=
  {x | ∃ ρ ∈ states, x = (fun i => (ρ * A i).trace.re)}

noncomputable def scale (r : Plane) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin' (Matrix.diagonal r)

theorem scale_apply (r x : Plane) (i : Fin 2) : scale r x i = r i * x i := by
  fin_cases i <;> simp [scale, Matrix.toLin'_apply]

theorem jointRange_scale (states : Set Bipartite) (r : Plane) (A : Fin 2 → Bipartite) :
    jointRange states (fun i => (r i : ℂ) • A i) = scale r '' jointRange states A := by
  ext x
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨fun i => (ρ*A i).trace.re, ⟨ρ,hρ,rfl⟩, ?_⟩
    funext i
    simp [scale_apply, Matrix.trace_smul, Complex.mul_re]
  · rintro ⟨_, ⟨ρ,hρ,rfl⟩, rfl⟩
    refine ⟨ρ,hρ,?_⟩
    funext i
    simp [scale_apply, Matrix.trace_smul, Complex.mul_re]

theorem volume_scale (r : Plane) (S : Set Plane) :
    volume (scale r '' S) = ENNReal.ofReal |r 0 * r 1| * volume S := by
  rw [Measure.addHaar_image_linearMap]
  simp [scale, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two]

theorem obs_ne_zero_of_volume_pos (A : Fin 2 → Bipartite)
    (hvol : 0 < volume (jointRange density A)) (i : Fin 2) : A i ≠ 0 := by
  intro hi
  let r : Plane := fun j => if j=i then 0 else 1
  have hr : (fun j => (r j : ℂ) • A j) = A := by
    funext j
    by_cases h : j=i
    · subst j
      simp [hi]
    · simp [r,h]
  have hz : r 0 * r 1 = 0 := by fin_cases i <;> simp [r]
  have hv := jointRange_scale density r A
  rw [hr] at hv
  rw [hv, volume_scale, hz, abs_zero, ENNReal.ofReal_zero, zero_mul] at hvol
  exact (lt_irrefl _ hvol)

theorem factors_ne_zero {A : Fin 2 → Bipartite}
    (hvol : 0 < volume (jointRange density A)) (i : Fin 2) {B C : Local}
    (h : A i = B ⊗ₖ C) : B ≠ 0 ∧ C ≠ 0 := by
  constructor
  · intro hB
    exact obs_ne_zero_of_volume_pos A hvol i (by simp [h,hB])
  · intro hC
    exact obs_ne_zero_of_volume_pos A hvol i (by simp [h,hC])

def qubit (a : ℝ) (z : ℂ) : Local :=
  !![(a : ℂ), z; star z, -(a : ℂ)]

theorem qubit_form {B : Local} (hB : B.IsHermitian) (ht : B.trace = 0) :
    B = qubit (B 0 0).re (B 0 1) := by
  have h00 := congrArg (fun M : Local => M 0 0) hB.eq
  have h10 := congrArg (fun M : Local => M 1 0) hB.eq
  simp only [Matrix.conjTranspose_apply] at h00 h10
  have im0 : (B 0 0).im = 0 := by
    have h := congrArg Complex.im h00
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hDiag : B 0 0 = ((B 0 0).re : ℂ) := by
    apply Complex.ext <;> simp [im0]
  have h11 : B 1 1 = -(B 0 0) := by
    rw [Matrix.trace_fin_two, add_eq_zero_iff_neg_eq] at ht
    exact ht.symm
  ext i j
  fin_cases i <;> fin_cases j
  · exact hDiag
  · rfl
  · exact h10.symm
  · change B 1 1 = -((B 0 0).re : ℂ)
    rw [h11, ← hDiag]

theorem qubit_sq (a : ℝ) (z : ℂ) :
    qubit a z * qubit a z = ((a^2 + ‖z‖^2 : ℝ) : ℂ) • (1 : Local) := by
  have h₁ : z * (starRingEnd ℂ) z = (‖z‖ : ℂ)^2 := Complex.mul_conj' z
  have h₂ : (starRingEnd ℂ) z * z = (‖z‖ : ℂ)^2 := by rw [mul_comm, h₁]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubit, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂] <;> ring

noncomputable def radius (B : Local) : ℝ :=
  Real.sqrt ((B 0 0).re^2 + ‖B 0 1‖^2)

theorem radius_sq (B : Local) : radius B^2 = (B 0 0).re^2 + ‖B 0 1‖^2 :=
  Real.sq_sqrt (by positivity)

theorem radius_pos {B : Local} (hB : B.IsHermitian) (ht : B.trace = 0) (hn : B ≠ 0) :
    0 < radius B := by
  apply Real.sqrt_pos_of_pos
  by_contra! h
  have ha : (B 0 0).re = 0 := by nlinarith only [h, sq_nonneg ‖B 0 1‖]
  have hz : B 0 1 = 0 := norm_eq_zero.mp (by nlinarith only [h, sq_nonneg (B 0 0).re])
  apply hn
  rw [qubit_form hB ht, ha, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubit]

noncomputable def normalize (B : Local) : Local := ((radius B : ℂ)⁻¹) • B

theorem normalized_local {B : Local} (hB : B.IsHermitian) (ht : B.trace = 0) (hn : B ≠ 0) :
    (normalize B).IsHermitian ∧ (normalize B).trace = 0 ∧ normalize B * normalize B = 1 := by
  have hr := (radius_pos hB ht hn).ne'
  have hBB : B * B = ((radius B^2 : ℝ) : ℂ) • (1 : Local) := by
    rw [radius_sq]
    nth_rw 1 2 [qubit_form hB ht]
    exact qubit_sq _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [normalize, Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq]
    simp
  · simp [normalize, Matrix.trace_smul, ht]
  · rw [normalize, smul_mul_assoc, mul_smul_comm, hBB]
    have hc : (radius B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    simp only [Complex.ofReal_pow, smul_smul]
    rw [show (↑(radius B) : ℂ)⁻¹ * ((↑(radius B) : ℂ)⁻¹ * (↑(radius B) : ℂ)^2) = 1 by
      field_simp, one_smul]

theorem eq_scale_normalize (B : Local) (h : 0 < radius B) :
    B = (radius B : ℂ) • normalize B := by
  rw [normalize, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne'), one_smul]

def isUnitTraceless (B : Local) : Prop :=
  B.IsHermitian ∧ B.trace = 0 ∧ B*B=1

theorem normalizeRawPair (A : Fin 2 → Bipartite) (hA : ∀ i, isLocallyTracelessProduct (A i))
    (hvol : 0 < volume (jointRange density A)) :
    ∃ (B C : Fin 2 → Local) (r : Plane),
      (∀ i, isUnitTraceless (B i) ∧ isUnitTraceless (C i) ∧ 0 < r i ∧
        A i = (r i : ℂ) • (B i ⊗ₖ C i)) ∧
      (0 < volume (jointRange density (fun i => B i ⊗ₖ C i))) ∧
      (volume (jointRange separable A) / volume (jointRange density A) =
        volume (jointRange separable (fun i => B i ⊗ₖ C i)) /
        volume (jointRange density (fun i => B i ⊗ₖ C i))) := by
  classical
  choose B C hB hC htB htC hfac using hA
  have hb i := factors_ne_zero hvol i (hfac i)
  have hpB i := radius_pos (hB i) (htB i) (hb i).1
  have hpC i := radius_pos (hC i) (htC i) (hb i).2
  let r : Plane := fun i => radius (B i) * radius (C i)
  let P : Fin 2 → Bipartite := fun i => normalize (B i) ⊗ₖ normalize (C i)
  have hr i : 0 < r i := mul_pos (hpB i) (hpC i)
  have hscale (i : Fin 2) : A i = (r i : ℂ) • P i := by
    rw [hfac i, eq_scale_normalize (B i) (hpB i), eq_scale_normalize (C i) (hpC i)]
    simp only [r,P,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Complex.ofReal_mul]
    rw [mul_comm]
  have hvolume (S : Set Bipartite) : volume (jointRange S A) =
      ENNReal.ofReal |r 0*r 1| * volume (jointRange S P) := by
    rw [show A=(fun i => (r i : ℂ) • P i) from funext hscale, jointRange_scale, volume_scale]
  have hpos : ENNReal.ofReal |r 0*r 1| ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (mul_pos (hr 0) (hr 1)).ne')).ne'
  refine ⟨fun i => normalize (B i), fun i => normalize (C i), r, ?_, ?_, ?_⟩
  · intro i
    exact ⟨normalized_local (hB i) (htB i) (hb i).1, normalized_local (hC i) (htC i) (hb i).2,
      hr i, hscale i⟩
  · rw [hvolume] at hvol
    exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hvol.ne')
  · change volume (jointRange separable A) / volume (jointRange density A) =
      volume (jointRange separable P) / volume (jointRange density P)
    rw [hvolume separable, hvolume density, ENNReal.mul_div_mul_left _ _ hpos ENNReal.ofReal_ne_top]

end Heca.TwoQubit
