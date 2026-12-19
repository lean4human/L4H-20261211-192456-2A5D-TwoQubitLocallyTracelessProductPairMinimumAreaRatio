import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder

namespace TwoQubitRange

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev TwoQubit := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev Point := Fin 2 → ℝ

def density {ι : Type*} [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

def expectation {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (A : Fin 2 → Matrix ι ι ℂ) : Point :=
  fun i => (ρ * A i).trace.re

def jointRange {ι : Type*} [Fintype ι] (A : Fin 2 → Matrix ι ι ℂ) : Set Point :=
  {x | ∃ ρ ∈ density, x = expectation ρ A}

def pauliZ : Qubit := !![1, 0; 0, -1]
def pauliX : Qubit := !![0, 1; 1, 0]

def planePauli (c s : ℝ) : Qubit :=
  !![(c : ℂ), (s : ℂ); (s : ℂ), -(c : ℂ)]

def ellipse (c s : ℝ) : Set Point :=
  {p | ∃ z x : ℝ, z ^ 2 + x ^ 2 ≤ 1 ∧ p = ![z, c * z + s * x]}

theorem expectation_planePauli (ρ : Qubit) (c s : ℝ) :
    (ρ * planePauli c s).trace.re =
      c * ((ρ 0 0).re - (ρ 1 1).re) + s * ((ρ 0 1).re + (ρ 1 0).re) := by
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, planePauli, Complex.mul_re]
  ring

theorem expectation_pauliZ (ρ : Qubit) :
    (ρ * pauliZ).trace.re = (ρ 0 0).re - (ρ 1 1).re := by
  change (ρ * planePauli 1 0).trace.re = _
  simpa only [one_mul, zero_mul, add_zero] using expectation_planePauli ρ 1 0

private theorem diag_im_zero {ρ : Qubit} (h : ρ.PosSemidef) (j : Fin 2) : (ρ j j).im = 0 := by
  simpa using (show (0 : ℂ) ≤ ρ j j from h.diag_nonneg).2.symm

theorem bloch_coordinates_in_disc {ρ : Qubit} (hρ : ρ ∈ density) :
    ((ρ 0 0).re - (ρ 1 1).re) ^ 2 + ((ρ 0 1).re + (ρ 1 0).re) ^ 2 ≤ 1 := by
  obtain ⟨hp, ht⟩ := hρ
  have htr := congrArg Complex.re ht
  simp [Matrix.trace, Fin.sum_univ_two] at htr
  have hlow := hp.det_nonneg.1
  simp only [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re,
    diag_im_zero hp, zero_mul, sub_zero, Complex.zero_re] at hlow
  have hsymm := hp.isHermitian.apply 1 0
  have hre := congrArg Complex.re hsymm
  have him := congrArg Complex.im hsymm
  simp at hre him
  rw [← hre, ← him] at hlow
  rw [← hre]
  have htrSq := congrArg (fun x : ℝ => x ^ 2) htr
  nlinarith only [hlow, htrSq, sq_nonneg (ρ 0 1).im]

private theorem planePauli_hermitian (z x : ℝ) : (planePauli z x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planePauli, Matrix.conjTranspose_apply]

private theorem planePauli_mul_self (z x : ℝ) :
    planePauli z x * planePauli z x = ((z ^ 2 + x ^ 2 : ℝ) : ℂ) • (1 : Qubit) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planePauli, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem posSemidef_hermitian_square {A : Qubit} (hA : A.IsHermitian) :
    (A * A).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  rwa [hA.eq] at h

noncomputable def discDensity (z x : ℝ) : Qubit :=
  ((1 / 2 : ℝ) : ℂ) • (1 + planePauli z x)

theorem discDensity_mem {z x : ℝ} (h : z ^ 2 + x ^ 2 ≤ 1) : discDensity z x ∈ density := by
  let S := planePauli z x
  have hHerm : (1 + S).IsHermitian := Matrix.isHermitian_one.add (planePauli_hermitian z x)
  have hsq := posSemidef_hermitian_square hHerm
  have hcoef : (0 : ℂ) ≤ ((1 - (z ^ 2 + x ^ 2) : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr h
  have hrem := (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).smul hcoef
  have halg : (1 + S) * (1 + S) + ((1 - (z ^ 2 + x ^ 2) : ℝ) : ℂ) • (1 : Qubit) =
      (2 : ℂ) • (1 + S) := by
    rw [add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, show S * S = ((z ^ 2 + x ^ 2 : ℝ) : ℂ) • (1 : Qubit) from
      planePauli_mul_self z x, Complex.ofReal_sub, Complex.ofReal_one, sub_smul]
    rw [show (2 : ℂ) • (1 + S) = (1 + S) + (1 + S) by module]
    module
  have hsum := hsq.add hrem
  rw [halg] at hsum
  have hq : (0 : ℂ) ≤ ((1 / 4 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hscaled := hsum.smul hq
  have heq : ((1 / 4 : ℝ) : ℂ) * (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  refine ⟨?_, ?_⟩
  · simpa only [discDensity, S, smul_smul, heq] using hscaled
  · simp [discDensity, planePauli, Matrix.trace, Fin.sum_univ_two]
    ring

theorem discDensity_coordinates (z x : ℝ) :
    ((discDensity z x) 0 0).re - ((discDensity z x) 1 1).re = z ∧
      ((discDensity z x) 0 1).re + ((discDensity z x) 1 0).re = x := by
  constructor <;>
    simp [discDensity, planePauli, Complex.mul_re] <;> ring

theorem jointRange_pauli_ellipse (c s : ℝ) :
    jointRange (![pauliZ, planePauli c s] : Fin 2 → Qubit) = ellipse c s := by
  ext p
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨_, _, bloch_coordinates_in_disc hρ, ?_⟩
    funext i
    fin_cases i
    · exact expectation_pauliZ ρ
    · exact expectation_planePauli ρ c s
  · rintro ⟨z, x, h, rfl⟩
    obtain ⟨hz, hx⟩ := discDensity_coordinates z x
    refine ⟨discDensity z x, discDensity_mem h, ?_⟩
    funext i
    fin_cases i
    · exact hz.symm.trans (expectation_pauliZ _).symm
    · simp [expectation, expectation_planePauli, hz, hx]

end TwoQubitRange
