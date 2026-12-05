import OMAStatements.S_mo_507196

/-!
# A counterexample to Marcel K. Goh's sum-product monotonicity question

For A = {301 + 24i | 0 ≤ i ≤ 9} as a finite subset of the reals,
increasing h = 924253162587040062998649 by one decreases |(hA)·A| by seven.
We transfer to natural numbers, translate all ten progressions by a common
offset so their members are multiples of their respective steps, and count
their union by inclusion–exclusion on intersections of intervals of multiples.

Source: https://mathoverflow.net/questions/507196
-/

namespace OMA.Goh

open scoped Pointwise

/-- Multiples of a positive step in the half-open interval (lo, hi]. -/
structure Block where
  lo : ℕ
  hi : ℕ
  step : ℕ
  pos : 0 < step

def Block.elems (b : Block) : Finset ℕ :=
  (Finset.Ioc (b.lo / b.step) (b.hi / b.step)).image (· * b.step)

lemma Block.mem_elems {b : Block} {x : ℕ} :
    x ∈ b.elems ↔ b.lo < x ∧ x ≤ b.hi ∧ b.step ∣ x := by
  simp only [Block.elems, Finset.mem_image, Finset.mem_Ioc,
    Nat.div_lt_iff_lt_mul b.pos, Nat.le_div_iff_mul_le b.pos]
  constructor
  · rintro ⟨k, ⟨hlo, hhi⟩, rfl⟩
    exact ⟨hlo, hhi, dvd_mul_left _ _⟩
  · rintro ⟨hlo, hhi, k, rfl⟩
    exact ⟨k, by simpa [mul_comm] using And.intro hlo hhi, Nat.mul_comm ..⟩

def Block.size (b : Block) : ℕ := b.hi / b.step - b.lo / b.step

lemma Block.card_elems (b : Block) : b.elems.card = b.size := by
  rw [Block.elems, Finset.card_image_of_injective, Nat.card_Ioc]
  · rfl
  · intro i j h
    exact Nat.mul_left_cancel b.pos (by simpa [Nat.mul_comm] using h)

def Block.meet (b c : Block) : Block :=
  ⟨max b.lo c.lo, min b.hi c.hi, Nat.lcm b.step c.step, Nat.lcm_pos b.pos c.pos⟩

lemma Block.elems_meet (b c : Block) : (b.meet c).elems = b.elems ∩ c.elems := by
  ext x
  simp only [Block.mem_elems, Finset.mem_inter, Block.meet, max_lt_iff, le_min_iff,
    Nat.lcm_dvd_iff]
  tauto

def Q0 : List Block → Finset ℕ
  | [] => ∅
  | b :: bs => b.elems ∪ Q0 bs

lemma Q18 {bs : List Block} {x : ℕ} :
    x ∈ Q0 bs ↔ ∃ b ∈ bs, x ∈ b.elems := by
  induction bs with
  | nil => simp [Q0]
  | cons b bs ih => simp [Q0, ih]

def Q7 (w : Block) : List Block → ℕ
  | [] => 0
  | b :: bs => (w.meet b).size + Q7 w bs - Q7 (w.meet b) bs

lemma Q22 (w : Block) (bs : List Block) :
    (w.elems ∩ Q0 bs).card = Q7 w bs := by
  induction bs generalizing w with
  | nil => simp [Q0, Q7]
  | cons b bs ih =>
    rw [Q0, Finset.inter_union_distrib_left, Q7,
      ← Block.card_elems, ← ih, ← ih, Block.elems_meet]
    have H := Finset.card_union_add_card_inter (w.elems ∩ b.elems) (w.elems ∩ Q0 bs)
    have E : (w.elems ∩ b.elems) ∩ (w.elems ∩ Q0 bs) =
        (w.elems ∩ b.elems) ∩ Q0 bs := by ext; simp; tauto
    rw [E] at H
    omega

def Q6 : List Block → ℕ
  | [] => 0
  | b :: bs => b.size + Q6 bs - Q7 b bs

lemma Q16 (bs : List Block) : (Q0 bs).card = Q6 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [Q0, Q6, ← Block.card_elems, ← ih, ← Q22]
    have H := Finset.card_union_add_card_inter b.elems (Q0 bs)
    omega

def Q2 : Finset ℕ := {301, 325, 349, 373, 397, 421, 445, 469, 493, 517}

def Q5 (t : ℕ) : Finset ℕ :=
  (Finset.range (9*t+1)).image (fun k : ℕ => 301*t+24*k)

lemma Q3 {t y : ℕ} :
    y ∈ Q5 t ↔ ∃ i ≤ 9*t, 301*t+24*i = y := by
  simp [Q5]

lemma Q13 : Q2 = Q5 1 := by decide

lemma Q23 (t : ℕ) : t • Q2 = Q5 t := by
  induction t with
  | zero => rw [zero_nsmul]; decide
  | succ t ih =>
    rw [succ_nsmul, ih, Q13]
    ext y
    rw [Finset.mem_add, Q3]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Q3.mp hu
      obtain ⟨j, hj, rfl⟩ := Q3.mp hv
      exact ⟨i+j, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      let i := min k (9*t)
      let j := k-i
      have hi : i ≤ 9*t := min_le_right _ _
      have he : i ≤ k := min_le_left _ _
      have hj : j ≤ 9 := by dsimp [j,i]; omega
      exact ⟨_, Q3.mpr ⟨i, hi, rfl⟩,
        _, Q3.mpr ⟨j, by omega, rfl⟩, by dsimp [j]; omega⟩

noncomputable def Q4 : Finset ℝ := Q2.image (Nat.castRingHom ℝ)

lemma Q20 (t : ℕ) :
    t • Q4 = (Q5 t).image (Nat.castRingHom ℝ) := by
  rw [← Q23, Finset.image_nsmul]
  rfl

lemma Q21 (t : ℕ) :
    ((t • Q4)*Q4).card = (Q5 t * Q2).card := by
  rw [Q20, Q4, ← Finset.image_mul, Finset.card_image_of_injective]
  exact Nat.cast_injective

def Q11 : List ℕ := [301, 325, 349, 373, 397, 421, 445, 469, 493, 517]

def Q1 : ℕ := 42053518897710322866438575

lemma Q24 {a : ℕ} (ha : a ∈ Q11) : 0 < a := by
  simp only [Q11, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h <;> omega

def Q19 (t a : ℕ) : Block where
  lo := t * (Q1 + 301 * a) - 1
  hi := t * (Q1 + 517 * a)
  step := 24 * max a 1
  pos := Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))

def Q8 (t : ℕ) : List Block := Q11.map (Q19 t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma Q15 :
    Q6 (Q8 924253162587040062998649) = 82576450023294683720152026 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma Q17 :
    Q6 (Q8 924253162587040062998650) = 82576450023294683720152019 := by
  decide +kernel

lemma Q9 {a : ℕ} : a ∈ Q11 ↔ a ∈ Q2 := by
  simp [Q11, Q2]

lemma Q25 {a : ℕ} (ha : a ∈ Q11) :
    24*a ∣ Q1 + 301*a := by
  simp only [Q11, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide

lemma Q12 {t a x : ℕ} (ht : 0 < t) (ha : a ∈ Q11) :
    x ∈ (Q19 t a).elems ↔
      ∃ k ≤ 9*t, x = Q1*t + (301*t + 24*k)*a := by
  have hpos : 0 < a := Q24 ha
  have hbasepos : 0 < t*(Q1 + 301*a) := by
    exact Nat.mul_pos ht (by unfold Q1; positivity)
  have hdvd : 24*a ∣ t*(Q1 + 301*a) :=
    dvd_mul_of_dvd_right (Q25 ha) t
  rw [Block.mem_elems]
  change (t*(Q1 + 301*a)-1 < x ∧ x ≤ t*(Q1+517*a) ∧ 24*max a 1 ∣ x) ↔ _
  rw [max_eq_left hpos]
  constructor
  · rintro ⟨hlo,hhi,hx⟩
    have hle : t*(Q1+301*a) ≤ x := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_sub hx hdvd
    have hxk : x = t*(Q1+301*a) + (24*a)*k := by omega
    refine ⟨k, ?_, ?_⟩
    · have hb : t*(Q1+517*a) = t*(Q1+301*a) + (24*a)*(9*t) := by ring
      rw [hb, hxk] at hhi
      exact (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hhi) (by positivity))
    · rw [hxk]; ring
  · rintro ⟨k,hk,rfl⟩
    have he : Q1*t+(301*t+24*k)*a = t*(Q1+301*a)+(24*a)*k := by ring
    have hb : t*(Q1+517*a) = t*(Q1+301*a)+(24*a)*(9*t) := by ring
    rw [he,hb]
    exact ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _,
      dvd_add hdvd (dvd_mul_right _ _)⟩

lemma Q14 (t : ℕ) (ht : 0 < t) :
    (Q5 t * Q2).card = (Q0 (Q8 t)).card := by
  have hsets : (Q5 t * Q2).image (fun y => Q1*t+y) =
      Q0 (Q8 t) := by
    ext x
    rw [Finset.mem_image, Q18]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨s,hs,a,ha,rfl⟩ := Finset.mem_mul.mp hy
      obtain ⟨k,hk,rfl⟩ := Q3.mp hs
      have hal := Q9.mpr ha
      exact ⟨Q19 t a, List.mem_map.mpr ⟨a,hal,rfl⟩,
        (Q12 ht hal).mpr ⟨k,hk,rfl⟩⟩
    · rintro ⟨b,hb,hx⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      obtain ⟨k,hk,rfl⟩ := (Q12 ht ha).mp hx
      exact ⟨_, Finset.mem_mul.mpr ⟨_, Q3.mpr ⟨k,hk,rfl⟩,
        a,Q9.mp ha,rfl⟩, rfl⟩
  rw [← hsets, Finset.card_image_of_injective]
  exact fun _ _ h => Nat.add_left_cancel h

lemma Q10 (t : ℕ) (ht : 0 < t) :
    ((t • Q4) * Q4).card = Q6 (Q8 t) := by
  rw [Q21, Q14 t ht, Q16]

/-- Refutation of Goh’s Statement 1. -/
lemma refutation : ¬ (type_of% @OMA.S_mo_507196.main) := by
  intro h
  have hcard := h Q4 924253162587040062998649 (by decide)
  rw [Q10 _ (by decide), Q10 _ (by decide)] at hcard
  rw [Q15] at hcard
  change 82576450023294683720152026 ≤
    Q6 (Q8 924253162587040062998650) at hcard
  rw [Q17] at hcard
  exact (by decide : ¬ (82576450023294683720152026 ≤ 82576450023294683720152019)) hcard

/-- Goh's Statement 2 also fails, by taking B to be the h-fold sumset. -/
lemma Q26 :
    ¬ (∀ A B : Finset ℝ, (B * A).card ≤ ((A + B) * A).card) := by
  intro hyp
  apply refutation
  intro A h _
  rw [succ_nsmul, add_comm (h • A)]
  exact hyp A (h • A)

end OMA.Goh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507196.main) := OMA.Goh.refutation
