import Mathlib

namespace TwoQubitArea

abbrev Point := ℝ × ℝ

def disk : Set Point := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

def ellipse (a b : ℝ) : Set Point :=
  (fun p : Point => (a * p.1, b * p.2)) '' disk

def hull (a b c d : ℝ) : Set Point :=
  convexHull ℝ (ellipse a b ∪ ellipse c d)

def linearForm (u v : ℝ) : Point →ₗ[ℝ] ℝ :=
  u • LinearMap.fst ℝ ℝ ℝ + v • LinearMap.snd ℝ ℝ ℝ

@[simp] theorem linearForm_apply (u v : ℝ) (p : Point) :
    linearForm u v p = u*p.1 + v*p.2 := by simp [linearForm, smul_eq_mul]

private theorem ellipse_le (a b u v t : ℝ) (ht : 0 ≤ t)
    (htop : (a*u)^2 + (b*v)^2 ≤ t^2) {p : Point}
    (hp : p ∈ ellipse a b) : linearForm u v p ≤ t := by
  rcases hp with ⟨⟨x,y⟩,hxy,rfl⟩
  have hxy' : x^2+y^2 ≤ 1 := hxy
  rw [linearForm_apply]
  change u*(a*x) + v*(b*y) ≤ t
  have h1 : (u*(a*x)+v*(b*y))^2 ≤ ((a*u)^2+(b*v)^2)*(x^2+y^2) := by
    nlinarith [sq_nonneg ((a*u)*y-(b*v)*x)]
  have h2 : ((a*u)^2+(b*v)^2)*(x^2+y^2) ≤ t^2 :=
    (mul_le_mul_of_nonneg_left hxy' (by positivity)).trans (by simpa using htop)
  nlinarith [h1.trans h2]

private theorem hull_le (a b c d u v t : ℝ) (ht : 0 ≤ t)
    (hK : (a*u)^2+(b*v)^2 ≤ t^2) (hL : (c*u)^2+(d*v)^2 ≤ t^2)
    {p : Point} (hp : p ∈ hull a b c d) : linearForm u v p ≤ t := by
  have hconv : Convex ℝ {p : Point | linearForm u v p ≤ t} := by
    intro x hx y hy k l hk hl hkl
    change linearForm u v x ≤ t at hx
    change linearForm u v y ≤ t at hy
    change linearForm u v (k • x + l • y) ≤ t
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx hk, mul_le_mul_of_nonneg_left hy hl]
  refine convexHull_min ?_ hconv hp
  rintro x (hx | hx)
  · exact ellipse_le a b u v t ht hK hx
  · exact ellipse_le c d u v t ht hL hx

theorem hull_first_quadrant_sum_le {a b c d : ℝ}
    (hK : a^2+b^2=1) (hL : c^2+d^2=1)
    {p : Point} (hp : p ∈ hull a b c d) : p.1+p.2 ≤ 1 := by
  simpa using hull_le a b c d 1 1 1 (by norm_num)
    (by simpa using hK.le) (by simpa using hL.le) hp

private theorem low_support {a b c d u v : ℝ}
    (hK : a^2+b^2=1) (hL : c^2+d^2=1)
    (hc : 0 ≤ c) (hca : c ≤ a) (hv : 0 ≤ v) (hvu : v ≤ u) :
    (c*u)^2 + (d*v)^2 ≤ (a*u)^2 + (b*v)^2 := by
  have h1 : 0 ≤ a^2-c^2 := by nlinarith
  have h2 : 0 ≤ u^2-v^2 := by nlinarith
  nlinarith [mul_nonneg h1 h2, congrArg (fun x => x*v^2) hK,
    congrArg (fun x => x*v^2) hL]

theorem hull_lower_sector {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a)
    (hK : a^2+b^2=1) (hL : c^2+d^2=1)
    {p : Point} (hp : p ∈ hull a b c d) (hpy : 0 ≤ p.2)
    (hbelow : a^2*p.2 ≤ b^2*p.1) :
    p ∈ ellipse a b := by
  let u := p.1/a^2
  let v := p.2/b^2
  have hv : 0 ≤ v := by positivity
  have hvu : v ≤ u := by
    dsimp [u,v]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa [mul_comm] using hbelow)
  let q := (a*u)^2 + (b*v)^2
  have hq : 0 ≤ q := by positivity
  have h := hull_le a b c d u v (Real.sqrt q) (Real.sqrt_nonneg q)
    (by rw [Real.sq_sqrt hq]) (by rw [Real.sq_sqrt hq]; exact low_support hK hL hc hca hv hvu) hp
  rw [linearForm_apply] at h
  have hdot : u*p.1+v*p.2=q := by
    dsimp [q,u,v]
    field_simp
  rw [hdot] at h
  have hqone : q ≤ 1 := by
    by_contra! hh
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q]
  refine ⟨(p.1/a,p.2/b), ?_, ?_⟩
  · change (p.1/a)^2+(p.2/b)^2≤1
    convert hqone using 1
    dsimp [q,u,v]
    field_simp
  · apply Prod.ext
    · change a * (p.1 / a) = p.1
      field_simp
    · change b * (p.2 / b) = p.2
      field_simp

theorem ellipse_coord_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : Point} (hp : p ∈ ellipse a b) :
    (-a ≤ p.1 ∧ p.1 ≤ a) ∧ (-b ≤ p.2 ∧ p.2 ≤ b) := by
  rcases hp with ⟨⟨x,y⟩,hxy,rfl⟩
  have hd : x^2 + y^2 ≤ 1 := hxy
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
  exact ⟨⟨by simpa using mul_le_mul_of_nonneg_left hx.1 ha,
    by simpa using mul_le_mul_of_nonneg_left hx.2 ha⟩,
    ⟨by simpa using mul_le_mul_of_nonneg_left hy.1 hb,
      by simpa using mul_le_mul_of_nonneg_left hy.2 hb⟩⟩

theorem ellipse_horizontal_axis {a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc (-a) a) : (x,0) ∈ ellipse a b := by
  rcases ha.eq_or_lt with rfl | ha
  · have hx0 : x = 0 := by simpa using hx
    exact ⟨(0,0), by norm_num [disk], by simp [hx0]⟩
  have h : -1 ≤ x/a ∧ x/a ≤ 1 := by
    exact ⟨(le_div_iff₀ ha).mpr (by simpa using hx.1),
      (div_le_iff₀ ha).mpr (by simpa using hx.2)⟩
  refine ⟨(x/a,0), ?_, ?_⟩
  · change (x/a)^2+(0 : ℝ)^2≤1
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by linarith [h.1] : (0:ℝ) ≤ 1+x/a))]
  · apply Prod.ext
    · change a*(x/a) = x
      field_simp
    · simp

theorem ellipse_vertical_axis {a b y : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Set.Icc (-b) b) : (0,y) ∈ ellipse a b := by
  obtain ⟨⟨x,t⟩,ht,he⟩ := ellipse_horizontal_axis (b := a) hb hy
  exact ⟨(t,x), by simpa [disk, add_comm] using ht, congrArg Prod.swap he⟩

private def swapMap : Point →ₗ[ℝ] Point :=
  (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)

private theorem swapMap_ellipse (a b : ℝ) :
    swapMap '' ellipse a b = ellipse b a := by
  ext p
  constructor
  · rintro ⟨_, ⟨⟨x,y⟩,hxy,rfl⟩,rfl⟩
    exact ⟨(y,x), by simpa [disk, add_comm] using hxy,rfl⟩
  · rintro ⟨⟨x,y⟩,hxy,rfl⟩
    exact ⟨(a*y,b*x), ⟨(y,x), by simpa [disk, add_comm] using hxy,rfl⟩,rfl⟩

theorem hull_upper_sector {a b c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hb : 0 ≤ b) (hbd : b ≤ d)
    (hK : a^2+b^2=1) (hL : c^2+d^2=1)
    {p : Point} (hp : p ∈ hull a b c d) (hpx : 0 ≤ p.1)
    (habove : d^2*p.1 ≤ c^2*p.2) :
    p ∈ ellipse c d := by
  have hswap : swapMap '' hull a b c d = hull d c b a := by
    unfold hull
    rw [swapMap.image_convexHull, Set.image_union, swapMap_ellipse, swapMap_ellipse,
      Set.union_comm]
  have hmem : swapMap p ∈ hull d c b a := hswap ▸ Set.mem_image_of_mem swapMap hp
  have he := hull_lower_sector hd hc hb hbd (by linarith [hL]) (by linarith [hK])
    hmem hpx habove
  rw [← swapMap_ellipse] at he
  obtain ⟨z,hz,heq⟩ := he
  have hm : z = p := by
    apply Prod.ext
    · exact congrArg Prod.snd heq
    · exact congrArg Prod.fst heq
  exact hm ▸ hz

end TwoQubitArea
