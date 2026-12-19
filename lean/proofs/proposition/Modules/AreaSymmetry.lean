import AreaLower
import SectorArea

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TwoQubitArea

private def coordinate (vertical : Bool) (p : Point) : ℝ :=
  if vertical then p.1 else p.2

private def reflect (vertical : Bool) : Point →ₗ[ℝ] Point :=
  let a : ℝ := if vertical then -1 else 1
  let b : ℝ := if vertical then 1 else -1
  (a • LinearMap.fst ℝ ℝ ℝ).prod (b • LinearMap.snd ℝ ℝ ℝ)

@[simp] private theorem reflect_true (p : Point) : reflect true p = (-p.1,p.2) := by
  simp [reflect]

@[simp] private theorem reflect_false (p : Point) : reflect false p = (p.1,-p.2) := by
  simp [reflect]

private theorem reflect_involution (vertical : Bool) (p : Point) :
    reflect vertical (reflect vertical p) = p := by
  cases vertical <;> simp

private theorem coordinate_reflect (vertical : Bool) (p : Point) :
    coordinate vertical (reflect vertical p) = -coordinate vertical p := by
  cases vertical <;> simp [coordinate]

private theorem volume_reflect (vertical : Bool) (S : Set Point) :
    volume ((reflect vertical) '' S) = volume S := by
  cases vertical
  · simpa using TwoQubitSectorArea.volume_linearImage 1 0 0 (-1) S
  · simpa using TwoQubitSectorArea.volume_linearImage (-1) 0 0 1 S

private def positiveHalf (vertical : Bool) (K : Set Point) : Set Point :=
  K ∩ {p | 0 < coordinate vertical p}

private theorem positiveHalf_measurable (vertical : Bool) {K : Set Point}
    (hK : MeasurableSet K) : MeasurableSet (positiveHalf vertical K) := by
  apply hK.inter
  have h : Continuous (coordinate vertical) := by
    cases vertical
    · exact continuous_snd
    · exact continuous_fst
  exact measurableSet_lt measurable_const h.measurable

def strictQuadrant : Set Point := {p | 0 < p.1 ∧ 0 < p.2}

private theorem volume_eq_twice_positiveHalf {K : Set Point} (hK : MeasurableSet K)
    (vertical : Bool) (hreflect : ∀ p ∈ K, reflect vertical p ∈ K) :
    volume K = 2 * volume (positiveHalf vertical K) := by
  have himage : reflect vertical '' positiveHalf vertical K =
      K ∩ {p | coordinate vertical p < 0} := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hpos⟩, rfl⟩
      exact ⟨hreflect q hq, (coordinate_reflect vertical q).trans_lt (neg_neg_of_pos hpos)⟩
    · rintro ⟨hp, hneg⟩
      refine ⟨reflect vertical p, ⟨hreflect p hp, ?_⟩, reflect_involution vertical p⟩
      change 0 < coordinate vertical (reflect vertical p)
      rw [coordinate_reflect]
      exact neg_pos.mpr hneg
  have hvol := volume_reflect vertical (positiveHalf vertical K)
  rw [himage] at hvol
  have hsplit := volume_missing_line K hK vertical
  change volume (positiveHalf vertical K) + volume (K ∩ {p | coordinate vertical p < 0}) =
    volume K at hsplit
  rw [hvol, ← two_mul] at hsplit
  exact hsplit.symm

/-- A measurable set invariant under both coordinate reflections has four
times the area of its strict first quadrant. -/
theorem volume_eq_four_mul_strictQuadrant {K : Set Point} (hK : MeasurableSet K)
    (hx : ∀ p : Point, p ∈ K → (-p.1,p.2) ∈ K)
    (hy : ∀ p : Point, p ∈ K → (p.1,-p.2) ∈ K) :
    volume K = 4 * volume (K ∩ strictQuadrant) := by
  have hfirst := volume_eq_twice_positiveHalf hK true (by simpa using hx)
  have hsecond := volume_eq_twice_positiveHalf (positiveHalf_measurable true hK) false (by
    intro p hp
    exact ⟨by simpa using hy p hp.1, by simpa [coordinate] using hp.2⟩)
  have hQ : positiveHalf false (positiveHalf true K) = K ∩ strictQuadrant := by
    ext p
    simp [positiveHalf, strictQuadrant, coordinate, and_assoc]
  rw [hfirst, hsecond, hQ, ← mul_assoc, show (2 : ENNReal) * 2 = 4 by norm_num]

theorem compact_disk : IsCompact disk := by
  have hC : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hc : IsClosed disk := isClosed_le (by fun_prop) continuous_const
  refine hC.of_isClosed_subset hc ?_
  rintro ⟨x,y⟩ h
  change x^2+y^2 ≤ 1 at h
  exact ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
    ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩

theorem compact_ellipse (a b : ℝ) : IsCompact (ellipse a b) :=
  compact_disk.image (by fun_prop)

private theorem convex_disk : Convex ℝ disk := by
  rintro ⟨x₁,x₂⟩ hx ⟨y₁,y₂⟩ hy s t hs ht hst
  change x₁^2+x₂^2 ≤ 1 at hx
  change y₁^2+y₂^2 ≤ 1 at hy
  change (s*x₁+t*y₁)^2+(s*x₂+t*y₂)^2 ≤ 1
  have h₁ := mul_le_mul_of_nonneg_left hx hs
  have h₂ := mul_le_mul_of_nonneg_left hy ht
  have h₃ := mul_nonneg (mul_nonneg hs ht) (add_nonneg (sq_nonneg (x₁-y₁))
    (sq_nonneg (x₂-y₂)))
  have hid : (s*x₁+t*y₁)^2+(s*x₂+t*y₂)^2 =
      (s+t)*(s*(x₁^2+x₂^2)+t*(y₁^2+y₂^2)) -
        s*t*((x₁-y₁)^2+(x₂-y₂)^2) := by ring
  rw [hid, hst, one_mul]
  linarith

theorem convex_ellipse (a b : ℝ) : Convex ℝ (ellipse a b) := by
  let f : Point →ₗ[ℝ] Point := (a • LinearMap.fst ℝ ℝ ℝ).prod (b • LinearMap.snd ℝ ℝ ℝ)
  exact convex_disk.linear_image f

private theorem ellipse_zero (a b : ℝ) : (0 : Point) ∈ ellipse a b := by
  refine ⟨0, ?_, ?_⟩ <;> simp [disk]

theorem compact_hull (a b c d : ℝ) : IsCompact (hull a b c d) := by
  let f : (Point × Point) × ℝ → Point := fun x => x.2 • (x.1.2-x.1.1)+x.1.1
  have he : hull a b c d = f '' ((ellipse a b ×ˢ ellipse c d) ×ˢ Icc 0 1) := by
    unfold hull
    rw [(convex_ellipse a b).convexHull_union (convex_ellipse c d)
      ⟨0,ellipse_zero a b⟩ ⟨0,ellipse_zero c d⟩]
    ext p
    constructor
    · intro hp
      obtain ⟨x,hx,y,hy,hxy⟩ := mem_convexJoin.mp hp
      rw [segment_eq_image_lineMap] at hxy
      obtain ⟨r,hr,hrp⟩ := hxy
      exact ⟨((x,y),r), ⟨⟨hx,hy⟩,hr⟩, by simpa [f, AffineMap.lineMap_apply] using hrp⟩
    · rintro ⟨⟨⟨x,y⟩,r⟩,⟨⟨hx,hy⟩,hr⟩,rfl⟩
      apply mem_convexJoin.mpr
      refine ⟨x,hx,y,hy,?_⟩
      rw [segment_eq_image_lineMap]
      exact ⟨r,hr,by simp [f, AffineMap.lineMap_apply]⟩
  rw [he]
  exact (((compact_ellipse a b).prod (compact_ellipse c d)).prod isCompact_Icc).image
    (by dsimp [f]; fun_prop)

private theorem reflect_ellipse_mem (a b : ℝ) (vertical : Bool) {p : Point}
    (hp : p ∈ ellipse a b) : reflect vertical p ∈ ellipse a b := by
  rcases hp with ⟨⟨u,v⟩,hp,rfl⟩
  change u^2+v^2 ≤ 1 at hp
  cases vertical
  · exact ⟨(u,-v), by simpa [disk] using hp, by simp [mul_neg]⟩
  · exact ⟨(-u,v), by simpa [disk] using hp, by simp [mul_neg]⟩

private theorem image_reflect_ellipse (a b : ℝ) (vertical : Bool) :
    (reflect vertical) '' ellipse a b = ellipse a b := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact reflect_ellipse_mem a b vertical hp
  · intro p hp
    exact ⟨reflect vertical p, reflect_ellipse_mem a b vertical hp, reflect_involution vertical p⟩

private theorem reflect_hull_mem (a b c d : ℝ) (vertical : Bool) {p : Point}
    (hp : p ∈ hull a b c d) : reflect vertical p ∈ hull a b c d := by
  have h : (reflect vertical) '' hull a b c d = hull a b c d := by
    unfold hull
    rw [LinearMap.image_convexHull, Set.image_union, image_reflect_ellipse, image_reflect_ellipse]
  rw [← h]
  exact ⟨p,hp,rfl⟩

theorem volume_ellipse_eq_four_mul_strictQuadrant (a b : ℝ) :
    volume (ellipse a b) = 4 * volume (ellipse a b ∩ strictQuadrant) :=
  volume_eq_four_mul_strictQuadrant (compact_ellipse a b).measurableSet
    (fun p hp => by simpa using reflect_ellipse_mem a b true (p := p) hp)
    (fun p hp => by simpa using reflect_ellipse_mem a b false (p := p) hp)

theorem volume_hull_eq_four_mul_strictQuadrant (a b c d : ℝ) :
    volume (hull a b c d) = 4 * volume (hull a b c d ∩ strictQuadrant) :=
  volume_eq_four_mul_strictQuadrant (compact_hull a b c d).measurableSet
    (fun p hp => by simpa using reflect_hull_mem a b c d true (p := p) hp)
    (fun p hp => by simpa using reflect_hull_mem a b c d false (p := p) hp)

theorem compact_ellipse_sum (a b c d : ℝ) : IsCompact (ellipse a b + ellipse c d) :=
  (compact_ellipse a b).add (compact_ellipse c d)

private theorem reflect_ellipse_sum_mem (a b c d : ℝ) (vertical : Bool) {p : Point}
    (hp : p ∈ ellipse a b + ellipse c d) : reflect vertical p ∈ ellipse a b + ellipse c d := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hp
  exact Set.mem_add.mpr ⟨reflect vertical x, reflect_ellipse_mem a b vertical hx,
    reflect vertical y, reflect_ellipse_mem c d vertical hy, (map_add _ _ _).symm⟩

theorem volume_ellipse_sum_eq_four_mul_strictQuadrant (a b c d : ℝ) :
    volume (ellipse a b + ellipse c d) = 4 * volume ((ellipse a b + ellipse c d) ∩ strictQuadrant) :=
  volume_eq_four_mul_strictQuadrant (compact_ellipse_sum a b c d).measurableSet
    (fun p hp => by simpa using reflect_ellipse_sum_mem a b c d true (p := p) hp)
    (fun p hp => by simpa using reflect_ellipse_sum_mem a b c d false (p := p) hp)

theorem volume_disk_strictQuadrant :
    volume (disk ∩ strictQuadrant) = ENNReal.ofReal (Real.pi / 4) := by
  let S := TwoQubitSectorArea.sector (Real.pi / 2)
  have hS : volume S = ENNReal.ofReal (Real.pi / 4) := by
    dsimp [S]
    rw [TwoQubitSectorArea.volume_sector (by linarith [Real.pi_pos])]
    congr 1
    ring
  have hsub : disk ∩ strictQuadrant ⊆ S := by
    rintro p ⟨hp,hQ⟩
    exact TwoQubitSectorArea.mem_sector_of_disk (by positivity) hQ.1.le hQ.2.le hp
      (by simpa using hQ.1.le)
  let axes : Set Point := (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
    ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ))
  have haxes : volume axes = 0 := by
    apply measure_union_null
    · change ((volume : Measure ℝ).prod volume) (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = _
      rw [Measure.prod_prod, measure_singleton, zero_mul]
    · change ((volume : Measure ℝ).prod volume) ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = _
      rw [Measure.prod_prod, measure_singleton, mul_zero]
  have hsuper : S ⊆ (disk ∩ strictQuadrant) ∪ axes := by
    rintro _ ⟨⟨r, θ⟩,⟨hr,hθ⟩,rfl⟩
    change r ∈ Icc (0 : ℝ) 1 at hr
    change θ ∈ Icc (0 : ℝ) (Real.pi / 2) at hθ
    rw [polarCoord_symm_apply]
    have hx : 0 ≤ r * Real.cos θ := mul_nonneg hr.1
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, Real.pi_pos]) hθ.2)
    have hy : 0 ≤ r * Real.sin θ := mul_nonneg hr.1
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
    rcases eq_or_lt_of_le hx with hx₀ | hxpos
    · exact Or.inr (Or.inl ⟨by simpa using hx₀.symm, mem_univ _⟩)
    · rcases eq_or_lt_of_le hy with hy₀ | hypos
      · exact Or.inr (Or.inr ⟨mem_univ _, by simpa using hy₀.symm⟩)
      · left
        refine ⟨?_,hxpos,hypos⟩
        change (r * Real.cos θ)^2 + (r * Real.sin θ)^2 ≤ 1
        calc
          _ = r^2*(Real.sin θ^2+Real.cos θ^2) := by ring
          _ ≤ 1 := by rw [Real.sin_sq_add_cos_sq, mul_one]; nlinarith [hr.1, hr.2]
  rw [← hS]
  apply le_antisymm (measure_mono hsub)
  exact (measure_mono hsuper).trans ((measure_union_le _ _).trans_eq (by rw [haxes,add_zero]))

theorem volume_disk : volume disk = ENNReal.ofReal Real.pi := by
  have hdisk : ellipse 1 1 = disk := by simp [ellipse]
  rw [← hdisk, volume_ellipse_eq_four_mul_strictQuadrant, hdisk, volume_disk_strictQuadrant,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

theorem volume_ellipse (a b : ℝ) :
    volume (ellipse a b) = ENNReal.ofReal (|a*b| * Real.pi) := by
  have h := TwoQubitSectorArea.volume_linearImage a 0 0 b disk
  simp only [zero_mul, add_zero, zero_add, sub_zero, volume_disk] at h
  rw [← ENNReal.ofReal_mul (abs_nonneg _)] at h
  exact h

theorem volume_ellipse_strictQuadrant (a b : ℝ) :
    volume (ellipse a b ∩ strictQuadrant) = ENNReal.ofReal (|a*b| * Real.pi / 4) := by
  have hfour := volume_ellipse_eq_four_mul_strictQuadrant a b
  rw [volume_ellipse] at hfour
  calc
    _ = (1 / 4 : ENNReal) * (4 * volume (ellipse a b ∩ strictQuadrant)) := by
      rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
    _ = _ := by
      rw [← hfour]
      have hn : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
        norm_num
      rw [hn, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      congr 1
      ring

end TwoQubitArea
