import LocalConjugation

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix

namespace Heca.TwoQubit

def pauliZ : Local := qubit 1 0
def pauliX : Local := qubit 0 1

theorem qubit_hermitian (a : ℝ) (z : ℂ) : (qubit a z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [qubit]

theorem qubit_trace (a : ℝ) (z : ℂ) : (qubit a z).trace = 0 := by
  simp [qubit, Matrix.trace_fin_two]

def swapUnitary : unitary Local :=
  ⟨pauliX, by
    have hh := (qubit_hermitian 0 1).eq
    change pauliXᴴ = pauliX at hh
    have hs : pauliX*pauliX=1 := by norm_num [pauliX,qubit_sq]
    constructor
    · change pauliXᴴ * pauliX = 1
      rw [hh,hs]
    · change pauliX * pauliXᴴ = 1
      rw [hh,hs]
  ⟩

theorem swap_neg_z : conjugate swapUnitary (-pauliZ) = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugate_apply,swapUnitary,pauliX,pauliZ,qubit,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]

theorem conjugate_mul (U V : unitary Local) (T : Local) :
    conjugate (U*V) T = conjugate U (conjugate V T) := by
  exact Unitary.conjStarAlgAut_mul_apply U V T

theorem conjugate_to_z {A : Local} (hA : isUnitTraceless A) :
    ∃ U : unitary Local, conjugate U A = pauliZ := by
  obtain ⟨hH,ht,hs⟩ := hA
  let U := star hH.eigenvectorUnitary
  let e := hH.eigenvalues
  have hd : conjugate U A = diagonal (fun i => (e i : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have ht' := trace_conjugate U A
  rw [hd, ht, Matrix.trace_diagonal, Fin.sum_univ_two] at ht'
  have hsum : e 1 = -e 0 := by
    have h := congrArg Complex.re ht'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
    linarith only [h]
  have hmul : conjugate U A * conjugate U A = 1 := by
    rw [← map_mul, hs, map_one]
  rw [hd, Matrix.diagonal_mul_diagonal] at hmul
  have hm := congrArg (fun M : Local => M 0 0) hmul
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hm
  have hm' : e 0 * e 0 = 1 := Complex.ofReal_injective (by
    push_cast
    exact hm)
  have hf : (e 0-1)*(e 0+1)=0 := by nlinarith only [hm']
  rcases mul_eq_zero.mp hf with hp | hn
  · have heq : e 0 = 1 := sub_eq_zero.mp hp
    refine ⟨U,?_⟩
    rw [hd]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauliZ,qubit,Matrix.diagonal_apply,heq,hsum]
  · have heq : e 0 = -1 := eq_neg_of_add_eq_zero_left hn
    have hh : conjugate U A = -pauliZ := by
      rw [hd]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [pauliZ,qubit,Matrix.diagonal_apply,heq,hsum]
    exact ⟨swapUnitary*U, by rw [conjugate_mul,hh,swap_neg_z]⟩

theorem conjugate_isUnitTraceless (U : unitary Local) {A : Local} (hA : isUnitTraceless A) :
    isUnitTraceless (conjugate U A) := by
  obtain ⟨hh,ht,hs⟩ := hA
  refine ⟨?_, (trace_conjugate U A).trans ht, ?_⟩
  · change star (conjugate U A) = conjugate U A
    rw [← map_star, show star A = A from hh.eq]
  · rw [← map_mul, hs, map_one]

def phaseUnitary (u : ℂ) (hu : u * (starRingEnd ℂ) u = 1) : unitary Local :=
  ⟨diagonal ![1,u], by
    have hs : (starRingEnd ℂ) u * u = 1 := by rw [mul_comm,hu]
    constructor
    · change (diagonal ![1,u])ᴴ * diagonal ![1,u] = 1
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    · change (diagonal ![1,u] : Local) * (diagonal ![1,u])ᴴ = 1
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hu]⟩

theorem phase_qubit (a : ℝ) (u z : ℂ) (hu : u * (starRingEnd ℂ) u = 1) :
    conjugate (phaseUnitary u hu) (qubit a z) = qubit a (z * star u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugate_apply,phaseUnitary,qubit,Matrix.diagonal_apply,Matrix.mul_apply,
      mul_comm,mul_left_comm]
  rw [← mul_assoc, mul_comm u (a : ℂ), mul_assoc, hu, mul_one]

theorem phase_remove (z : ℂ) :
    ∃ u : ℂ, u * star u = 1 ∧ z * star u = (‖z‖ : ℂ) := by
  by_cases h : z=0
  · exact ⟨1, by simp, by simp [h]⟩
  let d : ℂ := (‖z‖ : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  have hstar : star d = d := by simp [d]
  have hmul : z * star z = d^2 := Complex.mul_conj' _
  refine ⟨z/d, ?_, ?_⟩
  · rw [star_div₀,hstar,div_mul_div_comm,hmul,← pow_two,div_self (pow_ne_zero _ hd)]
  · rw [star_div₀,hstar,← mul_div_assoc,hmul,pow_two,mul_div_cancel_right₀ _ hd]

theorem qubit_unit_coords {a : ℝ} {z : ℂ} (h : qubit a z * qubit a z = 1) :
    a^2 + ‖z‖^2=1 := by
  rw [qubit_sq] at h
  have he := congrArg (fun M : Local => M 0 0) h
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at he
  exact Complex.ofReal_injective (by simpa using he)

theorem conjugate_pair_to_plane {A B : Local} (hA : isUnitTraceless A)
    (hB : isUnitTraceless B) :
    ∃ (U : unitary Local) (θ : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi ∧
      conjugate U A = pauliZ ∧
      conjugate U B = qubit (Real.cos θ) (Real.sin θ : ℂ) := by
  obtain ⟨U,hU⟩ := conjugate_to_z hA
  let T := conjugate U B
  have hT := conjugate_isUnitTraceless U hB
  let a := (T 0 0).re
  let z := T 0 1
  have hQ : T = qubit a z := qubit_form hT.1 hT.2.1
  have hs : a^2+‖z‖^2=1 := qubit_unit_coords (by rw [← hQ]; exact hT.2.2)
  have hc : Real.cos (Real.arccos a) = a :=
    Real.cos_arccos (by nlinarith only [hs, sq_nonneg ‖z‖])
      (by nlinarith only [hs, sq_nonneg ‖z‖])
  have ht : Real.sin (Real.arccos a) = ‖z‖ := by
    rw [Real.sin_arccos,show 1-a^2=‖z‖^2 by linarith only [hs],
      Real.sqrt_sq (norm_nonneg z)]
  obtain ⟨u,hu,huz⟩ := phase_remove z
  refine ⟨phaseUnitary u hu * U, Real.arccos a, Real.arccos_nonneg _,Real.arccos_le_pi _, ?_,?_⟩
  · rw [conjugate_mul,hU,pauliZ,phase_qubit,zero_mul]
  · rw [conjugate_mul,show conjugate U B = T from rfl,hQ,phase_qubit,huz,hc,ht]

end Heca.TwoQubit
