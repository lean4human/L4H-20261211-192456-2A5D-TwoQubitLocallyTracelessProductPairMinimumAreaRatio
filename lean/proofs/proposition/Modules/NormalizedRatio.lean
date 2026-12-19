import AreaRatio
import AxisTransform
import RangeBridge

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace TwoA5D

private theorem volume_axisEquiv_mul (s : Set (ℝ × ℝ)) :
    2 * volume (axisEquiv '' s) = volume s := by
  have hfun : ⇑axisEquiv = fun p : ℝ × ℝ =>
      (1/2*p.1 + 1/2*p.2, (-1/2)*p.1 + 1/2*p.2) := by
    funext p
    change ((p.1+p.2)/2,(p.2-p.1)/2) = _
    apply Prod.ext <;> ring
  rw [hfun, TwoQubitSectorArea.volume_linearImage]
  have hgeom : (1/2 : ℝ)*(1/2) - (1/2)*(-1/2) = 1/2 := by norm_num
  rw [hgeom, abs_of_pos (by norm_num : (0 : ℝ) < 1/2), ← mul_assoc,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem normalized_area_inequality {α β : ℝ} (hα : α ∈ Icc 0 Real.pi)
    (hβ : β ∈ Icc 0 Real.pi) :
    volume (TwoQubitRange.jointRange (pauliProductPair α β)) ≤
      2 * volume {x : Fin 2 → ℝ | ∃ ρ, IsSeparable ρ ∧
        x = (fun i => (ρ * pauliProductPair α β i).trace.re)} := by
  rw [fullJointRange_pauliProductPair, sepJointRange_pauliProductPair_exact,
    volume_pairToFinTwo_image, volume_pairToFinTwo_image]
  have h := TwoQubitArea.axis_ellipse_area_comparison (axisAngle_mem_Icc (α-β)).1
    (axisAngle_order hα hβ) (axisAngle_mem_Icc (α+β)).2
  rw [← image_axis_hull (α-β) (α+β), ← image_axis_mean (α-β) (α+β)] at h
  rw [add_comm (ellipse (α+β)) (ellipse (α-β))]
  rw [← volume_axisEquiv_mul (convexHull ℝ (ellipse (α-β) ∪ ellipse (α+β))),
    ← volume_axisEquiv_mul ((1/2:ℝ) • (ellipse (α-β) + ellipse (α+β))), ← mul_assoc]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ≥0∞) ≤ 2)

theorem normalized_full_volume_lt_top (α β : ℝ) :
    volume (TwoQubitRange.jointRange (pauliProductPair α β)) < ∞ := by
  rw [fullJointRange_pauliProductPair, volume_pairToFinTwo_image, ← volume_axisEquiv_mul,
    image_axis_hull]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by norm_num)
    (TwoQubitArea.compact_hull _ _ _ _).measure_lt_top.ne)

end TwoA5D
