import HullGeometry

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TwoQubitArea

private theorem volume_product (s t : Set ℝ) :
    volume (s ×ˢ t : Set Point) = volume s * volume t :=
  Measure.prod_prod s t

theorem volume_missing_line (K : Set Point) (hK : MeasurableSet K)
    (vertical : Bool) :
    volume (K ∩ {p | 0 < if vertical then p.1 else p.2}) +
      volume (K ∩ {p | (if vertical then p.1 else p.2) < 0}) = volume K := by
  let coord : Point → ℝ := fun p => if vertical then p.1 else p.2
  have hcontinuous : Continuous coord := by
    cases vertical
    · exact continuous_snd
    · exact continuous_fst
  have hpos : MeasurableSet {p | 0 < coord p} := measurableSet_lt measurable_const hcontinuous.measurable
  have hneg : MeasurableSet {p | coord p < 0} := measurableSet_lt hcontinuous.measurable measurable_const
  have hz : volume {p | coord p = 0} = 0 := by
    cases vertical
    · have hs : {p : Point | coord p = 0} = (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
        ext p
        simp [coord]
      rw [hs]
      rw [volume_product, measure_singleton, mul_zero]
    · have hs : {p : Point | coord p = 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
        ext p
        simp [coord]
      rw [hs]
      rw [volume_product, measure_singleton, zero_mul]
  let U := K ∩ {p | 0 < coord p}
  let D := K ∩ {p | coord p < 0}
  have hdis : Disjoint U D := by
    rw [Set.disjoint_left]
    intro p hp hn
    have hp' : 0 < coord p := hp.2
    have hn' : coord p < 0 := hn.2
    exact (lt_asymm hp' hn')
  have hsub : K ⊆ (U ∪ D) ∪ {p | coord p = 0} := by
    intro p hp
    rcases lt_trichotomy (coord p) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hp,h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hp,h⟩)
  change volume U + volume D = volume K
  rw [← measure_union hdis (hK.inter hneg)]
  apply le_antisymm
  · exact measure_mono (union_subset inter_subset_left inter_subset_left)
  · exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hz, add_zero]))

private def translate (v : Point) (s : Set Point) : Set Point :=
  (fun p => p-v) ⁻¹' s

private theorem translate_measurable {v : Point} {s : Set Point} (hs : MeasurableSet s) :
    MeasurableSet (translate v s) :=
  hs.preimage (measurable_id.sub_const v)

private theorem volume_translate (v : Point) (s : Set Point) :
    volume (translate v s) = volume s := by
  unfold translate
  simpa only [sub_eq_add_neg] using (measure_preimage_add_right (μ := (volume : Measure Point)) (-v) s)

theorem rectangle_and_translates {K L : Set Point} {a d : ℝ}
    (hK : MeasurableSet K) (hL : MeasurableSet L)
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hKb : ∀ p ∈ K, -a ≤ p.1 ∧ p.1 ≤ a)
    (hLb : ∀ p ∈ L, -d ≤ p.2 ∧ p.2 ≤ d)
    (hKs : ∀ x ∈ Icc (-a) a, (x,0) ∈ K)
    (hLs : ∀ y ∈ Icc (-d) d, (0,y) ∈ L) :
    ENNReal.ofReal (4*a*d) + volume K + volume L ≤ volume (K + L) := by
  let B := Ioo (-a) a ×ˢ Ioo (-d) d
  let U := translate (0,d) (K ∩ {p | 0 < p.2})
  let D := translate (0,-d) (K ∩ {p | p.2 < 0})
  let R := translate (a,0) (L ∩ {p | 0 < p.1})
  let S := translate (-a,0) (L ∩ {p | p.1 < 0})
  have hD : MeasurableSet D :=
    translate_measurable (hK.inter (measurableSet_lt measurable_snd measurable_const))
  have hR : MeasurableSet R :=
    translate_measurable (hL.inter (measurableSet_lt measurable_const measurable_fst))
  have hS : MeasurableSet S :=
    translate_measurable (hL.inter (measurableSet_lt measurable_fst measurable_const))
  have hV (p : Point) (hp : p ∈ U ∪ D) :
      (-a ≤ p.1 ∧ p.1 ≤ a) ∧ (d < p.2 ∨ p.2 < -d) := by
    rcases hp with h | h
    · have hmem : p-(0,d) ∈ K ∩ {p | 0 < p.2} := h
      exact ⟨by simpa using hKb _ hmem.1, Or.inl (by
        have ht : (0 : ℝ) < p.2-d := hmem.2
        linarith)⟩
    · have hmem : p-(0,-d) ∈ K ∩ {p | p.2 < 0} := h
      exact ⟨by simpa using hKb _ hmem.1, Or.inr (by
        have ht : p.2-(-d) < (0 : ℝ) := hmem.2
        linarith)⟩
  have hH (p : Point) (hp : p ∈ R ∪ S) :
      (-d ≤ p.2 ∧ p.2 ≤ d) ∧ (a < p.1 ∨ p.1 < -a) := by
    rcases hp with h | h
    · have hmem : p-(a,0) ∈ L ∩ {p | 0 < p.1} := h
      exact ⟨by simpa using hLb _ hmem.1, Or.inl (by
        have ht : (0 : ℝ) < p.1-a := hmem.2
        linarith)⟩
    · have hmem : p-(-a,0) ∈ L ∩ {p | p.1 < 0} := h
      exact ⟨by simpa using hLb _ hmem.1, Or.inr (by
        have ht : p.1-(-a) < (0 : ℝ) := hmem.2
        linarith)⟩
  have hvd : Disjoint U D := by
    rw [Set.disjoint_left]
    intro p hp hn
    have hu : 0 < p.2-d := hp.2
    have hl : p.2-(-d) < 0 := hn.2
    linarith
  have hhd : Disjoint R S := by
    rw [Set.disjoint_left]
    intro p hp hn
    have hu : 0 < p.1-a := hp.2
    have hl : p.1-(-a) < 0 := hn.2
    linarith
  have hbv : Disjoint B (U ∪ D) := by
    rw [Set.disjoint_left]
    intro p hp hv
    have hy : -d < p.2 ∧ p.2 < d := hp.2
    rcases (hV p hv).2 with h | h <;> linarith
  have hbh : Disjoint (B ∪ (U ∪ D)) (R ∪ S) := by
    rw [Set.disjoint_left]
    intro p hp hh
    have hx : -a ≤ p.1 ∧ p.1 ≤ a := by
      rcases hp with hp | hp
      · have hi : -a < p.1 ∧ p.1 < a := hp.1
        exact ⟨hi.1.le,hi.2.le⟩
      · exact (hV p hp).1
    rcases (hH p hh).2 with h | h <;> linarith
  have hsub : (B ∪ (U ∪ D)) ∪ (R ∪ S) ⊆ K + L := by
    intro p hp
    rcases hp with (h | h) | h
    · have hx : -a < p.1 ∧ p.1 < a := h.1
      have hy : -d < p.2 ∧ p.2 < d := h.2
      exact ⟨(p.1,0),hKs _ ⟨hx.1.le,hx.2.le⟩,(0,p.2),hLs _ ⟨hy.1.le,hy.2.le⟩,
        by ext <;> simp⟩
    · rcases h with h | h
      · exact ⟨p-(0,d),h.1,(0,d),hLs d ⟨by linarith,le_rfl⟩,sub_add_cancel _ _⟩
      · exact ⟨p-(0,-d),h.1,(0,-d),hLs (-d) ⟨le_rfl, by linarith⟩,sub_add_cancel _ _⟩
    · rcases h with h | h
      · exact ⟨(a,0),hKs a ⟨by linarith,le_rfl⟩,p-(a,0),h.1,add_sub_cancel _ _⟩
      · exact ⟨(-a,0),hKs (-a) ⟨le_rfl,by linarith⟩,p-(-a,0),h.1,add_sub_cancel _ _⟩
  have hVB : volume B = ENNReal.ofReal (4*a*d) := by
    rw [volume_product, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hVV : volume (U ∪ D) = volume K := by
    rw [measure_union hvd hD, volume_translate, volume_translate]
    exact volume_missing_line K hK false
  have hVH : volume (R ∪ S) = volume L := by
    rw [measure_union hhd hS, volume_translate, volume_translate]
    exact volume_missing_line L hL true
  have hmeasV : MeasurableSet (U ∪ D) :=
    (translate_measurable (hK.inter (measurableSet_lt measurable_const measurable_snd))).union hD
  calc
    _ = volume ((B ∪ (U ∪ D)) ∪ (R ∪ S)) := by
      rw [measure_union hbh (hR.union hS), measure_union hbv hmeasV, hVB,hVV,hVH]
    _ ≤ _ := measure_mono hsub

end TwoQubitArea
