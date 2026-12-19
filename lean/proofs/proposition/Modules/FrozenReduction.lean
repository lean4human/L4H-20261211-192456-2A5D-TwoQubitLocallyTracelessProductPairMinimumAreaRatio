import Canonical

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix

namespace Heca.TwoQubit

noncomputable def planarAxis (θ : ℝ) : Local := qubit (Real.cos θ) (Real.sin θ : ℂ)

noncomputable def canonicalPair (α β : ℝ) : Fin 2 → Bipartite :=
  ![pauliZ ⊗ₖ pauliZ, planarAxis α ⊗ₖ planarAxis β]

noncomputable def areaRatio (A : Fin 2 → Bipartite) : ℝ≥0∞ :=
  volume (jointRange separable A) / volume (jointRange density A)

theorem canonicalProduct (α β : ℝ) (i : Fin 2) :
    isLocallyTracelessProduct (canonicalPair α β i) := by
  fin_cases i
  · exact ⟨pauliZ,pauliZ,qubit_hermitian _ _,qubit_hermitian _ _,
      qubit_trace _ _,qubit_trace _ _,rfl⟩
  · exact ⟨planarAxis α,planarAxis β,qubit_hermitian _ _,qubit_hermitian _ _,
      qubit_trace _ _,qubit_trace _ _,rfl⟩

theorem rawPair_to_canonical (A : Fin 2 → Bipartite) (hA : ∀ i, isLocallyTracelessProduct (A i))
    (hvol : 0 < volume (jointRange density A)) :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ Real.pi ∧ 0 ≤ β ∧ β ≤ Real.pi ∧
      0 < volume (jointRange density (canonicalPair α β)) ∧
      areaRatio A = areaRatio (canonicalPair α β) := by
  obtain ⟨B,C,r,hNorm,hP,hRatio⟩ := normalizeRawPair A hA hvol
  obtain ⟨U,α,hα,hαπ,hU0,hU1⟩ := conjugate_pair_to_plane (hNorm 0).1 (hNorm 1).1
  obtain ⟨V,β,hβ,hβπ,hV0,hV1⟩ := conjugate_pair_to_plane (hNorm 0).2.1 (hNorm 1).2.1
  let P : Fin 2 → Bipartite := fun i => B i ⊗ₖ C i
  have he : (fun i => conjugate (localTensor U V) (P i)) = canonicalPair α β := by
    funext i
    fin_cases i
    · change conjugate (localTensor U V) (B 0 ⊗ₖ C 0) = pauliZ ⊗ₖ pauliZ
      rw [conjugate_tensor,hU0,hV0]
    · change conjugate (localTensor U V) (B 1 ⊗ₖ C 1) = planarAxis α ⊗ₖ planarAxis β
      rw [conjugate_tensor,hU1,hV1]
      rfl
  have hD := jointRange_density_conjugate (localTensor U V) P
  have hS := jointRange_separable_conjugate U V P
  rw [he] at hD hS
  refine ⟨α,β,hα,hαπ,hβ,hβπ,?_ ,?_⟩
  · rw [hD]
    exact hP
  · unfold areaRatio
    rw [hD,hS]
    exact hRatio

end Heca.TwoQubit
