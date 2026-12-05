import FormalConjectures.ErdosProblems.«338»

/-! Shorter proof of Kelly's theorem: a basis of order 2 has restricted order at most 4. -/

theorem OMA.solution : type_of% @Erdos338.erdos_338.variants.kelly := by
  intro A hA
  let Good (m : ℕ) : Prop := ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ 4 ∧ ∑ x ∈ S, x = m
  have g1 {m} (h : m ∈ A) : Good m := ⟨{m}, by simpa using h, by simp, by simp⟩
  have g2 {x y m} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hm : x + y = m) : Good m :=
    ⟨{x, y}, by intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz <;>
      [exact hx; exact (Finset.mem_singleton.1 hz) ▸ hy],
      by rw [Finset.card_pair hxy]; omega, by rw [Finset.sum_pair hxy]; exact hm⟩
  have g3 {x y z m} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y) (hxz : x ≠ z)
      (hyz : y ≠ z) (hm : x + y + z = m) : Good m :=
    ⟨{x, y, z}, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                   rcases hw with rfl | rfl | rfl <;> assumption,
      Finset.card_le_three.trans (by decide),
      by rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; omega⟩
  have g4 {x y z w m} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
      (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
      (hm : x + y + z + w = m) : Good m :=
    ⟨{x, y, z, w}, by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl | rfl <;> assumption,
      Finset.card_le_four,
      by rw [Finset.sum_insert (by simp [hxy, hxz, hxw]), Finset.sum_insert (by simp [hyz, hyw]),
          Finset.sum_pair hzw]; omega⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hA
  set T := T₀ + 1
  have hT : ∀ n, T ≤ n → n ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, x + y = n := fun n hn => by
    obtain ⟨S, hS, hc, hs⟩ := hT₀ n (by omega)
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h | h | h
    · rw [Multiset.card_eq_zero.1 h] at hs; simp at hs; omega
    · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h; left; simp at hs; exact hs ▸ hS x (by simp)
    · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
      exact Or.inr ⟨x, hS x (by simp), y, hS y (by simp), by simpa using hs⟩
  have above {a b n} (hbad : ¬ Good (2 * a)) (hb : b ∈ A) (hab : a < b) (hn : b + n = 2 * a)
      (hTn : T ≤ n) : (∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ n) ∧ ∃ c ∈ A, c + c = n := by
    have h2 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ n := fun x hx y hy hxy hs =>
      hbad (g3 hb hx hy (by omega) (by omega) hxy (by omega))
    refine ⟨h2, ?_⟩
    rcases hT n hTn with h | ⟨x, hx, y, hy, hxy⟩
    · exact absurd (g2 hb h (by omega) hn) hbad
    · by_cases hne : x = y
      · exact ⟨x, hx, hne ▸ hxy⟩
      · exact absurd hxy (h2 x hx y hy hne)
  have half {a o v} (hTa : T ≤ a) (hbad : ¬ Good (2 * a)) (ho : o ∈ A) (hodd : o % 2 = 1)
      (hv : v ∈ A) (hev : v % 2 = 0) (hTv : T ≤ v) (h1 : o + 2 * v < a) (h2 : 2 * o + v < a) :
      o + v / 2 ∈ A ∧ o + v ∉ A := by
    have kv : ∀ y ∈ A, y + o + 2 * v = 2 * a → False := fun y hy hs => by
      obtain ⟨-, c, -, hc⟩ := above hbad hy (by omega) (n := o + 2 * v) (by omega) (by omega); omega
    have ko : ∀ y ∈ A, y + 2 * o + v = 2 * a → o + v / 2 ∈ A ∧ o + v ∉ A := fun y hy hs => by
      obtain ⟨hd, c, hc, hcc⟩ := above hbad hy (by omega) (n := 2 * o + v) (by omega) (by omega)
      exact ⟨(show c = o + v / 2 by omega) ▸ hc, fun hov => hd o ho _ hov (by omega) (by omega)⟩
    rcases hT (2 * a - o - v) (by omega) with h | ⟨x, hx, y, hy, hxy⟩
    · exact absurd (g3 ho hv h (by omega) (by omega) (by omega) (by omega)) hbad
    · by_cases hxo : x = o; · exact ko y hy (by omega)
      by_cases hxv : x = v; · exact (kv y hy (by omega)).elim
      by_cases hyo : y = o; · exact ko x hx (by omega)
      by_cases hyv : y = v; · exact (kv x hx (by omega)).elim
      exact absurd (g4 ho hv hx hy (by omega) (Ne.symm hxo) (Ne.symm hyo)
        (Ne.symm hxv) (Ne.symm hyv) (by omega) (by omega)) hbad
  have no4 {a o v} (hTa : T ≤ a) (hbad : ¬ Good (2 * a)) (ho : o ∈ A) (hodd : o % 2 = 1)
      (hv : v ∈ A) (hv4 : v % 4 = 0) (hTv : T ≤ v) (h : 2 * o + 3 * v < a) : False := by
    obtain ⟨hw, hov⟩ := half hTa hbad ho hodd hv (by omega) hTv (by omega) (by omega)
    obtain ⟨hw2, -⟩ := half hTa hbad hw (by omega) hv (by omega) hTv (by omega) (by omega)
    exact hov ((show o + v / 2 + v / 2 = o + v by omega) ▸ hw2)
  obtain ⟨o₁, ho₁, ho₁o⟩ : ∃ o ∈ A, o % 2 = 1 := by
    rcases hT (2 * T + 1) (by omega) with h | ⟨x, hx, y, hy, hxy⟩
    · exact ⟨_, h, by omega⟩
    · by_cases hx2 : x % 2 = 1
      · exact ⟨x, hx, hx2⟩
      · exact ⟨y, hy, by omega⟩
  suffices ∃ M, ∀ a, M ≤ a → Good (2 * a) by
    obtain ⟨M, hM⟩ := this
    refine Filter.eventually_atTop.2 ⟨2 * M + T, fun m hm => ?_⟩
    by_contra hbad
    rcases hT m (by omega) with h | ⟨x, hx, y, hy, hxy⟩
    · exact hbad (g1 h)
    · by_cases hne : x = y
      · exact hbad ((show m = 2 * x by omega) ▸ hM x (by omega))
      · exact hbad (g2 hx hy hne hxy)
  by_cases h1 : ∃ x ∈ A, ∃ y ∈ A, x % 2 = 1 ∧ y % 2 = 1 ∧ x < y ∧ T + 2 * x ≤ 2 * y
  · obtain ⟨x, hx, y, hy, hxo, hyo, hxy, hTxy⟩ := h1
    refine ⟨6 * y + T, fun a ha => by_contra fun hbad => ?_⟩
    have heA : 2 * a - 2 * y ∈ A := by
      rcases hT (2 * a - y) (by omega) with h | ⟨p, hp, q, hq, hpq⟩
      · exact absurd (g2 hy h (by omega) (by omega)) hbad
      · by_cases h1 : p = y; · exact (show q = 2 * a - 2 * y by omega) ▸ hq
        by_cases h2 : q = y; · exact (show p = 2 * a - 2 * y by omega) ▸ hp
        exact absurd (g3 hy hp hq (Ne.symm h1) (Ne.symm h2) (by omega) (by omega)) hbad
    have hv : 2 * y - 2 * x ∈ A := by
      rcases hT (2 * y - x) (by omega) with h | ⟨p, hp, q, hq, hpq⟩
      · exact absurd (g3 heA hx h (by omega) (by omega) (by omega) (by omega)) hbad
      · by_cases h1 : p = x; · exact (show q = 2 * y - 2 * x by omega) ▸ hq
        by_cases h2 : q = x; · exact (show p = 2 * y - 2 * x by omega) ▸ hp
        exact absurd (g4 heA hx hp hq (by omega) (by omega) (by omega) (Ne.symm h1)
          (Ne.symm h2) (by omega) (by omega)) hbad
    exact no4 (by omega) hbad hx hxo hv (by omega) (by omega) (by omega)
  · have hB : ∀ o ∈ A, o % 2 = 1 → o < o₁ + T := fun o ho hodd =>
      by_contra fun hcon => h1 ⟨o₁, ho₁, o, ho, ho₁o, hodd, by omega, by omega⟩
    by_cases h2 : ∃ v ∈ A, v % 4 = 0 ∧ T ≤ v
    · obtain ⟨v, hv, hv4, hTv⟩ := h2
      exact ⟨2 * o₁ + 3 * v + T + 1, fun a ha => by_contra fun hbad =>
        no4 (by omega) hbad ho₁ ho₁o hv hv4 hTv (by omega)⟩
    · have h2' : ∀ v ∈ A, v % 2 = 0 → T ≤ v → v % 4 = 2 := fun v hv hev hTv =>
        by_contra fun hcon => h2 ⟨v, hv, by omega, hTv⟩
      have split (n : ℕ) (hn : n % 2 = 1) (hb : o₁ + 3 * T ≤ n) :
          ∃ p ∈ A, ∃ q ∈ A, p % 2 = 1 ∧ q % 4 = 2 ∧ 2 * T ≤ q ∧ p + q = n := by
        rcases hT n (by omega) with h | ⟨x, hx, y, hy, hxy⟩
        · have := hB n h hn; omega
        · by_cases hx2 : x % 2 = 1
          · have := hB x hx hx2; exact ⟨x, hx, y, hy, hx2, h2' y hy (by omega) (by omega), by omega, hxy⟩
          · have := hB y hy (by omega); exact ⟨y, hy, x, hx, by omega, h2' x hx (by omega) (by omega), by omega, by omega⟩
      obtain ⟨p, hp, q, hq, hp2, hq4, hTq, hpq⟩ := split (4 * (o₁ + 3 * T) + 1) (by omega) (by omega)
      obtain ⟨p', hp', q', hq', hp2', hq4', hTq', hpq'⟩ := split (4 * (o₁ + 3 * T) + 3) (by omega) (by omega)
      refine ⟨2 * p + 2 * p' + 3 * q + T + 1, fun a ha => by_contra fun hbad => ?_⟩
      obtain ⟨hw, -⟩ := half (by omega) hbad hp hp2 hq (by omega) (by omega) (by omega) (by omega)
      obtain ⟨hw', -⟩ := half (by omega) hbad hp' hp2' hq (by omega) (by omega) (by omega) (by omega)
      have := h2' _ hw (by omega) (by omega); have := h2' _ hw' (by omega) (by omega); omega
