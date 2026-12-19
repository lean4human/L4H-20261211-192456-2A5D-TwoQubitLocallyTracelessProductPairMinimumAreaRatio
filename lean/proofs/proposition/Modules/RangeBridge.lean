import SepTrace
import BellSectors
import SectorArea

open MeasureTheory Set
open scoped Pointwise ENNReal Kronecker

namespace TwoA5D

theorem pairToFinTwo_image_ellipse (θ : ℝ) :
    pairToFinTwo '' ellipse θ = TwoQubitRange.ellipse (Real.cos θ) (Real.sin θ) := by
  rw [ellipse_eq_image_planeDisk, Set.image_image]
  ext p
  constructor
  · rintro ⟨⟨z,x⟩, h, rfl⟩
    exact ⟨z,x,h,rfl⟩
  · rintro ⟨z,x,h,rfl⟩
    exact ⟨(z,x),h,rfl⟩

theorem pauliProductPair_eq_productPair (α β : ℝ) :
    pauliProductPair α β = TwoQubitRange.productPair α β := by
  funext i
  fin_cases i
  · simp [pauliProductPair, TwoQubitRange.productPair, pauliPlane, TwoQubitRange.pauliZ]
  · simp [pauliProductPair, TwoQubitRange.productPair, pauliPlane, TwoQubitRange.planePauli]

theorem fullJointRange_pauliProductPair (α β : ℝ) :
    TwoQubitRange.jointRange (pauliProductPair α β) =
      pairToFinTwo '' convexHull ℝ (ellipse (α-β) ∪ ellipse (α+β)) := by
  rw [pauliProductPair_eq_productPair, TwoQubitRange.jointRange_productPair]
  change _ = pairToFinTwo.toLinearMap '' convexHull ℝ (ellipse (α-β) ∪ ellipse (α+β))
  rw [pairToFinTwo.toLinearMap.image_convexHull]
  change _ = convexHull ℝ (pairToFinTwo '' (ellipse (α-β) ∪ ellipse (α+β)))
  rw [Set.image_union, pairToFinTwo_image_ellipse, pairToFinTwo_image_ellipse]

theorem volume_pairToFinTwo_image (S : Set (ℝ × ℝ)) :
    volume (pairToFinTwo '' S) = volume S := by
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he : ⇑pairToFinTwo = e := by
    funext p i
    fin_cases i <;> rfl
  rw [he, e.image_eq_preimage_symm, ← e.symm.map_apply]
  rw [show Measure.map e.symm volume = volume from (volume_preserving_finTwoArrow ℝ).map_eq]

end TwoA5D
