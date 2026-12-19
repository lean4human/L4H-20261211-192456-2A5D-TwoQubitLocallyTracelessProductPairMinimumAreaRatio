import Normalize

open Matrix MeasureTheory Unitary
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix

namespace Heca.TwoQubit

def conjugate {n : Type*} [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ)) :
    Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ := conjStarAlgAut ℂ _ U

theorem conjugate_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (T : Matrix n n ℂ) :
    conjugate U T = (U : Matrix n n ℂ) * T * (U : Matrix n n ℂ)ᴴ := rfl

theorem trace_conjugate {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (T : Matrix n n ℂ) :
    (conjugate U T).trace = T.trace := by
  rw [conjugate_apply, Matrix.trace_mul_cycle]
  change ((((star U : unitary (Matrix n n ℂ)) : Matrix n n ℂ) * (U : Matrix n n ℂ)) * T).trace = _
  rw [Unitary.coe_star, Unitary.coe_star_mul_self, one_mul]

theorem conjugate_psd {n : Type*} [Fintype n] [DecidableEq n]
    {U : unitary (Matrix n n ℂ)} {T : Matrix n n ℂ} (h : T.PosSemidef) :
    (conjugate U T).PosSemidef :=
  h.mul_mul_conjTranspose_same _

theorem conjugate_inv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (T : Matrix n n ℂ) :
    conjugate U⁻¹ (conjugate U T) = T := by
  have h := (conjStarAlgAut_symm (S := ℂ) U)
  change (conjugate U).symm = conjugate (star U) at h
  rw [Unitary.star_eq_inv] at h
  rw [← h, StarAlgEquiv.symm_apply_apply]

def localTensor (U V : unitary Local) : unitary Bipartite :=
  ⟨(U : Local) ⊗ₖ (V : Local), by
    constructor
    · change ((U : Local) ⊗ₖ (V : Local))ᴴ * ((U : Local) ⊗ₖ (V : Local)) = 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      change (((star U : unitary Local) : Local) * (U : Local)) ⊗ₖ
        (((star V : unitary Local) : Local) * (V : Local)) = _
      rw [Unitary.coe_star, Unitary.coe_star,
        Unitary.coe_star_mul_self, Unitary.coe_star_mul_self, Matrix.one_kronecker_one]
    · change ((U : Local) ⊗ₖ (V : Local)) * ((U : Local) ⊗ₖ (V : Local))ᴴ = 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      change ((U : Local) * ((star U : unitary Local) : Local)) ⊗ₖ
        ((V : Local) * ((star V : unitary Local) : Local)) = _
      rw [Unitary.coe_mul_star_self, Unitary.coe_mul_star_self, Matrix.one_kronecker_one]⟩

theorem conjugate_tensor (U V : unitary Local) (B C : Local) :
    conjugate (localTensor U V) (B ⊗ₖ C) = conjugate U B ⊗ₖ conjugate V C := by
  simp only [conjugate_apply, localTensor, Matrix.conjTranspose_kronecker,
    Matrix.mul_kronecker_mul]

theorem localTensor_inv (U V : unitary Local) :
    (localTensor U V)⁻¹ = localTensor U⁻¹ V⁻¹ := by
  apply Subtype.ext
  change ((U : Local) ⊗ₖ (V : Local))ᴴ = ((U : Local)ᴴ ⊗ₖ (V : Local)ᴴ)
  exact Matrix.conjTranspose_kronecker _ _

theorem density_conjugate (U : unitary Bipartite) {ρ : Bipartite}
    (h : ρ ∈ density) : conjugate U ρ ∈ density :=
  ⟨conjugate_psd h.1, (trace_conjugate U ρ).trans h.2⟩

theorem localDensity_conjugate (U : unitary Local) {ρ : Local}
    (h : isLocalDensity ρ) : isLocalDensity (conjugate U ρ) :=
  ⟨conjugate_psd h.1, (trace_conjugate U ρ).trans h.2⟩

theorem separable_conjugate (U V : unitary Local) {ρ : Bipartite}
    (h : ρ ∈ separable) : conjugate (localTensor U V) ρ ∈ separable := by
  obtain ⟨n,weights,left,right,hloc,hsum,rfl⟩ := h
  refine ⟨n,weights,fun j => conjugate U (left j),fun j => conjugate V (right j),
    fun j => ⟨(hloc j).1,localDensity_conjugate U (hloc j).2.1,
      localDensity_conjugate V (hloc j).2.2⟩,hsum,?_⟩
  simp only [map_sum, map_smul, conjugate_tensor]

theorem jointRange_conjugate (S : Set Bipartite) (U : unitary Bipartite)
    (hf : ∀ ρ ∈ S, conjugate U ρ ∈ S)
    (hb : ∀ ρ ∈ S, conjugate U⁻¹ ρ ∈ S) (A : Fin 2 → Bipartite) :
    jointRange S (fun i => conjugate U (A i)) = jointRange S A := by
  have ht (T R : Bipartite) :
      (conjugate U T * conjugate U R).trace = (T*R).trace := by
    rw [← map_mul, trace_conjugate]
  ext x
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    refine ⟨conjugate U⁻¹ ρ,hb _ hρ,?_⟩
    funext i
    have h := ht (conjugate U⁻¹ ρ) (A i)
    have he := conjugate_inv_apply U⁻¹ ρ
    rw [inv_inv] at he
    rw [he] at h
    exact congrArg Complex.re h
  · rintro ⟨ρ,hρ,rfl⟩
    refine ⟨conjugate U ρ,hf _ hρ,?_⟩
    funext i
    exact congrArg Complex.re (ht ρ (A i)).symm

theorem jointRange_density_conjugate (U : unitary Bipartite) (A : Fin 2 → Bipartite) :
    jointRange density (fun i => conjugate U (A i)) = jointRange density A :=
  jointRange_conjugate density U (fun _ => density_conjugate U)
    (fun _ => density_conjugate U⁻¹) A

theorem jointRange_separable_conjugate (U V : unitary Local) (A : Fin 2 → Bipartite) :
    jointRange separable (fun i => conjugate (localTensor U V) (A i)) = jointRange separable A := by
  apply jointRange_conjugate
  · exact fun _ => separable_conjugate U V
  · rw [localTensor_inv]
    exact fun _ => separable_conjugate U⁻¹ V⁻¹

end Heca.TwoQubit
