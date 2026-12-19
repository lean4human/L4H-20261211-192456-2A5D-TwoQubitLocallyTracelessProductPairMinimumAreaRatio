import Target
import CanonicalBridge
import Attaining

open MeasureTheory
open scoped ENNReal

theorem wishpool_solution : wishpool_target_prop := by
  change IsLeast {r : ℝ≥0∞ | ∃ A : Fin 2 → Heca.TwoQubit.Bipartite,
    (∀ i, Heca.TwoQubit.isLocallyTracelessProduct (A i)) ∧
      0 < volume (Heca.TwoQubit.jointRange Heca.TwoQubit.density A) ∧
      r = Heca.TwoQubit.areaRatio A} (1/2)
  constructor
  · exact TwoA5D.half_mem_frozen_ratios
  · rintro r ⟨A,hA,hvol,rfl⟩
    obtain ⟨α,β,hα,hαπ,hβ,hβπ,hpos,heq⟩ := Heca.TwoQubit.rawPair_to_canonical A hA hvol
    rw [heq, TwoA5D.canonicalPair_eq_pauliProductPair]
    rw [TwoA5D.canonicalPair_eq_pauliProductPair] at hpos
    unfold Heca.TwoQubit.areaRatio
    let K := TwoA5D.pauliProductPair α β
    let S := volume (Heca.TwoQubit.jointRange Heca.TwoQubit.separable K)
    let H := volume (Heca.TwoQubit.jointRange Heca.TwoQubit.density K)
    change (1/2:ℝ≥0∞) ≤ S/H
    have h₀ : H ≠ 0 := ne_of_gt hpos
    have hfinite : H ≠ ∞ := (TwoA5D.normalized_full_volume_lt_top α β).ne
    have hArea : H ≤ 2*S := TwoA5D.normalized_area_inequality ⟨hα,hαπ⟩ ⟨hβ,hβπ⟩
    apply (ENNReal.le_div_iff_mul_le (.inl h₀) (.inl hfinite)).2
    have hmul := mul_le_mul_of_nonneg_left hArea (show (0:ℝ≥0∞) ≤ 1/2 by positivity)
    have h1 : ((1/2 : ℝ≥0∞)*2) = 1 := by
      rw [show (1/2 : ℝ≥0∞) = ENNReal.ofReal ((1:ℝ)/2) by simp,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rwa [← mul_assoc, h1, one_mul] at hmul
