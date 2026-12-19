import HullArea
import AreaSymmetry
import EllipseScalar

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace TwoQubitArea

private theorem volume_half (s : Set Point) :
    volume ((1/2 : ℝ) • s) = ENNReal.ofReal (1/4) * volume s := by
  have h := TwoQubitSectorArea.volume_linearImage (1/2) 0 0 (1/2) s
  simp only [zero_mul, add_zero, zero_add, sub_zero] at h
  have hset : ((1/2 : ℝ) • s) = (fun p : Point => ((1/2)*p.1,(1/2)*p.2)) '' s := rfl
  rw [hset, h]
  norm_num

theorem axis_ellipse_area_comparison {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    volume (hull (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y)) ≤
      2 * volume ((1/2 : ℝ) •
        (ellipse (Real.cos x) (Real.sin x) + ellipse (Real.cos y) (Real.sin y))) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · let E := ellipse (Real.cos x) (Real.sin x)
    have hE := convex_ellipse (Real.cos x) (Real.sin x)
    have hH : hull (Real.cos x) (Real.sin x) (Real.cos x) (Real.sin x) = E := by
      unfold hull
      rw [Set.union_self]
      exact hE.convexHull_eq
    rw [hH]
    change volume E ≤ 2 * volume ((1/2 : ℝ) • (E + E))
    have hsub : E ⊆ (1/2 : ℝ) • (E+E) := by
      intro p hp
      refine ⟨p+p, ⟨p,hp,p,hp,rfl⟩, ?_⟩
      change (1/2 : ℝ) • (p+p) = p
      rw [← two_smul ℝ p, smul_smul]
      norm_num
    calc
      volume E ≤ volume ((1/2 : ℝ) • (E+E)) := measure_mono hsub
      _ ≤ 2 * volume ((1/2 : ℝ) • (E+E)) := by
        nth_rw 1 [← one_mul (volume ((1/2 : ℝ) • (E+E)))]
        gcongr
        norm_num
  let a := Real.cos x
  let b := Real.sin x
  let c := Real.cos y
  let d := Real.sin y
  let W := a^2-c^2+a*b*x+c*d*(Real.pi/2-y)
  have ha : 0 ≤ a := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) (hxy.le.trans hy)
  have hb : 0 ≤ b := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hc : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) hy
  have hd : 0 ≤ d := Real.sin_nonneg_of_nonneg_of_le_pi (hx.trans hxy.le) (by linarith [Real.pi_pos])
  have hca : c ≤ a := (Real.strictAntiOn_cos ⟨hx,by linarith [Real.pi_pos]⟩
    ⟨hx.trans hxy.le,by linarith [Real.pi_pos]⟩ hxy).le
  have hW : 0 ≤ W := by
    have hs : 0 ≤ a^2-c^2 := by nlinarith
    unfold W
    positivity [sub_nonneg.mpr hy]
  have hUpper : volume (hull a b c d) ≤ ENNReal.ofReal (2*W) := by
    rw [volume_hull_eq_four_mul_strictQuadrant]
    have h := quadrant_hull_area_le hx hxy hy
    have h' : volume (hull a b c d ∩ strictQuadrant) ≤ ENNReal.ofReal (W/2) := h
    calc
      _ ≤ 4 * ENNReal.ofReal (W/2) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hLower : ENNReal.ofReal (4*a*d + Real.pi*(a*b+c*d)) ≤
      volume (ellipse a b + ellipse c d) := by
    have h := rectangle_and_translates
      (compact_ellipse a b).measurableSet (compact_ellipse c d).measurableSet ha hd
      (fun p hp => (ellipse_coord_bounds ha hb hp).1)
      (fun p hp => (ellipse_coord_bounds hc hd hp).2)
      (fun x hx => ellipse_horizontal_axis ha hx) (fun y hy => ellipse_vertical_axis hd hy)
    rw [volume_ellipse a b, volume_ellipse c d, abs_of_nonneg (mul_nonneg ha hb),
      abs_of_nonneg (mul_nonneg hc hd)] at h
    convert h using 1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hscalar : 4*W ≤ 4*a*d + Real.pi*(a*b+c*d) := by
    have h := TwoA5DEllipseScalar.hull_sector_bound x y hx hxy.le hy
    change a^2-c^2+a*b*(x-Real.pi/4)+c*d*(Real.pi/4-y)≤a*d at h
    unfold W
    nlinarith only [h]
  have hsum : 2 * volume (hull a b c d) ≤ volume (ellipse a b + ellipse c d) := by
    calc
      _ ≤ 2 * ENNReal.ofReal (2*W) := by gcongr
      _ = ENNReal.ofReal (4*W) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      _ ≤ _ := (ENNReal.ofReal_le_ofReal hscalar).trans hLower
  change volume (hull a b c d) ≤ 2 * volume ((1/2:ℝ) • (ellipse a b + ellipse c d))
  have h24 : (2:ℝ≥0∞) * ENNReal.ofReal (1/4) = ENNReal.ofReal (1/2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h12 : ENNReal.ofReal (1/2) * (2:ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [volume_half, ← mul_assoc, h24]
  have hh := mul_le_mul_of_nonneg_left hsum (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (1/2) by positivity)
  rw [← mul_assoc, h12, one_mul] at hh
  exact hh

end TwoQubitArea
