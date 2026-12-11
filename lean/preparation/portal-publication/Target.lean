import Mathlib

open MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker

def wishpool_target_prop : Prop :=
  let Local := Matrix (Fin 2) (Fin 2) ℂ
  let Bipartite := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  let isLocalDensity (ρ : Local) : Prop := ρ.PosSemidef ∧ ρ.trace = 1
  let density : Set Bipartite := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}
  let separable : Set Bipartite :=
    {ρ | ∃ (n : ℕ) (weights : Fin n → ℝ) (left right : Fin n → Local),
      (∀ j, 0 ≤ weights j ∧ isLocalDensity (left j) ∧ isLocalDensity (right j)) ∧
      (∑ j, weights j) = 1 ∧
      ρ = ∑ j, Complex.ofReal (weights j) • (left j ⊗ₖ right j)}
  let isLocallyTracelessProduct (A : Bipartite) : Prop :=
    ∃ B C : Local, B.IsHermitian ∧ C.IsHermitian ∧ B.trace = 0 ∧ C.trace = 0 ∧
      A = B ⊗ₖ C
  let jointRange (states : Set Bipartite) (A : Fin 2 → Bipartite) : Set (Fin 2 → ℝ) :=
    {x | ∃ ρ ∈ states, x = (fun i => (ρ * A i).trace.re)}
  IsLeast {r : ℝ≥0∞ | ∃ A : Fin 2 → Bipartite,
    (∀ i, isLocallyTracelessProduct (A i)) ∧
    0 < volume (jointRange density A) ∧
    r = volume (jointRange separable A) / volume (jointRange density A)} (1 / 2)
