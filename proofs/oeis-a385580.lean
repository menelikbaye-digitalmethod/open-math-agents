import OMAStatements.S_oeis_a385580

namespace A385580Proof

open OMA.S_oeis_a385580

lemma step_card {M N : Multiset (Multiset ℕ)} (h : Step M N) : N.card = M.card + 1 := by
  rcases h with ⟨P, hPM, a, _, r, _, _, rfl⟩
  have hpos : 0 < M.card := Multiset.card_pos.mpr (by rintro rfl; simp at hPM)
  rw [Multiset.card_add, Multiset.card_erase_of_mem hPM]
  have h2 : ({(P.erase a).cons r, (P.erase a).cons (a - r)} : Multiset (Multiset ℕ)).card = 2 := by
    simp
  rw [h2, Nat.pred_eq_sub_one]
  omega

lemma rtg_card_le {M N : Multiset (Multiset ℕ)} (h : Relation.ReflTransGen Step M N) :
    M.card ≤ N.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => rw [step_card hstep]; omega

lemma rtg_three_steps {M₀ M : Multiset (Multiset ℕ)} (hM₀ : M₀.card = 1) (hM : M.card = 4)
    (h : Relation.ReflTransGen Step M₀ M) :
    ∃ M₁ M₂, Step M₀ M₁ ∧ Step M₁ M₂ ∧ Step M₂ M := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨M₁, h01, h1⟩
  · omega
  have hc1 : M₁.card = 2 := by rw [step_card h01, hM₀]
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨M₂, h12, h2⟩
  · omega
  have hc2 : M₂.card = 3 := by rw [step_card h12, hc1]
  rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨M₃, h23, h3⟩
  · omega
  have hc3 : M₃.card = 4 := by rw [step_card h23, hc2]
  rcases Relation.ReflTransGen.cases_head h3 with rfl | ⟨M₄, h34, h4⟩
  · exact ⟨M₁, M₂, h01, h12, h23⟩
  · have hc4 : M₄.card = 5 := by rw [step_card h34, hc3]
    have hle := rtg_card_le h4
    omega

lemma mem_pair {α : Type*} {x a b : α} :
    x ∈ ({a, b} : Multiset α) ↔ x = a ∨ x = b := by
  simp [Multiset.insert_eq_cons]

lemma mem_triple {α : Type*} {x a b c : α} :
    x ∈ ({a, b, c} : Multiset α) ↔ x = a ∨ x = b ∨ x = c := by
  simp [Multiset.insert_eq_cons]

lemma mem_quad {α : Type*} {x a b c d : α} :
    x ∈ ({a, b, c, d} : Multiset α) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
  simp [Multiset.insert_eq_cons]

lemma mem_pair_add_pair {α : Type*} {x a b c d : α} :
    x ∈ (({a, b} : Multiset α) + {c, d}) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
  simp; tauto

lemma prod_triple (a b c : ℕ) : ({a, b, c} : Multiset ℕ).prod = a * b * c := by
  change (a ::ₘ b ::ₘ c ::ₘ 0).prod = a * b * c
  simp [mul_assoc]

lemma erase_pair_left {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Multiset α).erase a = {b} := by
  change (a ::ₘ b ::ₘ 0).erase a = b ::ₘ 0
  rw [Multiset.erase_cons_head]

lemma erase_pair_right {α : Type*} [DecidableEq α] (a b : α) (hne : b ≠ a) :
    ({a, b} : Multiset α).erase b = {a} := by
  change (a ::ₘ b ::ₘ 0).erase b = a ::ₘ 0
  rw [Multiset.erase_cons_tail _ hne.symm, Multiset.erase_cons_head]

lemma erase_triple_left {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Multiset α).erase a = {b, c} := by
  change (a ::ₘ b ::ₘ c ::ₘ 0).erase a = b ::ₘ c ::ₘ 0
  rw [Multiset.erase_cons_head]

lemma erase_triple_mid {α : Type*} [DecidableEq α] {a b c : α} (hne : b ≠ a) :
    ({a, b, c} : Multiset α).erase b = {a, c} := by
  change (a ::ₘ b ::ₘ c ::ₘ 0).erase b = a ::ₘ c ::ₘ 0
  rw [Multiset.erase_cons_tail _ hne.symm, Multiset.erase_cons_head]

lemma erase_triple_right {α : Type*} [DecidableEq α] {a b c : α} (h1 : c ≠ a) (h2 : c ≠ b) :
    ({a, b, c} : Multiset α).erase c = {a, b} := by
  change (a ::ₘ b ::ₘ c ::ₘ 0).erase c = a ::ₘ b ::ₘ 0
  rw [Multiset.erase_cons_tail _ h1.symm, Multiset.erase_cons_tail _ h2.symm,
    Multiset.erase_cons_head]

lemma triple_swap_12 {α : Type*} (a b c : α) : ({a, b, c} : Multiset α) = {b, a, c} := by
  change a ::ₘ b ::ₘ c ::ₘ 0 = b ::ₘ a ::ₘ c ::ₘ 0
  exact Multiset.cons_swap a b _

lemma triple_swap_23 {α : Type*} (a b c : α) : ({a, b, c} : Multiset α) = {a, c, b} := by
  change a ::ₘ b ::ₘ c ::ₘ 0 = a ::ₘ c ::ₘ b ::ₘ 0
  exact congrArg _ (Multiset.cons_swap b c _)

lemma triple_swap_13 {α : Type*} (a b c : α) : ({a, b, c} : Multiset α) = {c, b, a} := by
  calc ({a, b, c} : Multiset α) = {a, c, b} := triple_swap_23 a b c
    _ = {c, a, b} := triple_swap_12 a c b
    _ = {c, b, a} := triple_swap_23 c a b

lemma cons_pair_swap {α : Type*} (a b c : α) : a ::ₘ ({b, c} : Multiset α) = {b, a, c} :=
  Multiset.cons_swap a b _

lemma pair_split {α : Type*} [DecidableEq α] {a b x : α} (hx : x ∈ ({a, b} : Multiset α)) :
    (x = a ∧ ({a, b} : Multiset α).erase x = {b}) ∨
    (x = b ∧ ({a, b} : Multiset α).erase x = {a}) := by
  rw [mem_pair] at hx
  rcases hx with rfl | rfl
  · exact Or.inl ⟨rfl, erase_pair_left x b⟩
  · by_cases hba : x = a
    · subst hba
      exact Or.inl ⟨rfl, erase_pair_left x x⟩
    · exact Or.inr ⟨rfl, erase_pair_right a x hba⟩

lemma triple_erase_mem {α : Type*} [DecidableEq α] {a b c x : α}
    (hx : x ∈ ({a, b, c} : Multiset α)) :
    (x = a ∧ ({a, b, c} : Multiset α).erase x = {b, c}) ∨
    (x = b ∧ ({a, b, c} : Multiset α).erase x = {a, c}) ∨
    (x = c ∧ ({a, b, c} : Multiset α).erase x = {a, b}) := by
  rw [mem_triple] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, erase_triple_left x b c⟩
  · by_cases hba : x = a
    · subst hba
      exact Or.inl ⟨rfl, erase_triple_left x x c⟩
    · exact Or.inr (Or.inl ⟨rfl, erase_triple_mid hba⟩)
  · by_cases hca : x = a
    · subst hca
      exact Or.inl ⟨rfl, erase_triple_left x b x⟩
    · by_cases hcb : x = b
      · subst hcb
        exact Or.inr (Or.inl ⟨rfl, erase_triple_mid hca⟩)
      · exact Or.inr (Or.inr ⟨rfl, erase_triple_right hca hcb⟩)

lemma split_triple_side {a b c x r : ℕ} (hx : x ∈ ({a, b, c} : Multiset ℕ)) :
    ∃ y z : ℕ, ({a, b, c} : Multiset ℕ) = {x, y, z} ∧
      (({a, b, c} : Multiset ℕ).erase x).cons r = {r, y, z} ∧
      (({a, b, c} : Multiset ℕ).erase x).cons (x - r) = {x - r, y, z} := by
  rcases triple_erase_mem hx with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
  · refine ⟨b, c, rfl, ?_, ?_⟩
    · rw [he]; rfl
    · rw [he]; rfl
  · refine ⟨a, c, triple_swap_12 a x c, ?_, ?_⟩
    · rw [he]; rfl
    · rw [he]; rfl
  · refine ⟨a, b, ?_, ?_, ?_⟩
    · calc ({a, b, x} : Multiset ℕ) = {a, x, b} := triple_swap_23 a b x
        _ = {x, a, b} := triple_swap_12 a x b
    · rw [he]; rfl
    · rw [he]; rfl

lemma count_triple (p a b c : ℕ) :
    Multiset.count p {a, b, c} =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) + (if c = p then 1 else 0) := by
  change Multiset.count p (a ::ₘ b ::ₘ c ::ₘ 0) = _
  rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_zero]
  split_ifs <;> omega

lemma prod_eq_count_dvd {p a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} (hp : p.Prime)
    (ha₁ : 0 < a₁ ∧ a₁ ≤ p) (ha₂ : 0 < a₂ ∧ a₂ ≤ p) (ha₃ : 0 < a₃ ∧ a₃ ≤ p)
    (hb₁ : 0 < b₁ ∧ b₁ ≤ p) (hb₂ : 0 < b₂ ∧ b₂ ≤ p) (hb₃ : 0 < b₃ ∧ b₃ ≤ p)
    (hprod : a₁ * a₂ * a₃ = b₁ * b₂ * b₃) :
    Multiset.count p {a₁, a₂, a₃} = Multiset.count p {b₁, b₂, b₃} := by
  have : Fact p.Prime := ⟨hp⟩
  have hval : ∀ x : ℕ, 0 < x → x ≤ p → padicValNat p x = if x = p then 1 else 0 := by
    intro x hx0 hxp
    by_cases hxp_eq : x = p
    · subst hxp_eq; rw [padicValNat.self hp.one_lt]; simp
    · have hndvd : ¬ p ∣ x := fun hd =>
        hxp_eq (le_antisymm hxp (Nat.le_of_dvd hx0 hd))
      rw [if_neg hxp_eq]
      exact padicValNat.eq_zero_of_not_dvd hndvd
  have hvA : padicValNat p (a₁ * a₂ * a₃) =
      (if a₁ = p then 1 else 0) + (if a₂ = p then 1 else 0) + (if a₃ = p then 1 else 0) := by
    rw [padicValNat.mul (Nat.mul_pos ha₁.1 ha₂.1).ne' ha₃.1.ne',
      padicValNat.mul ha₁.1.ne' ha₂.1.ne',
      hval a₁ ha₁.1 ha₁.2, hval a₂ ha₂.1 ha₂.2, hval a₃ ha₃.1 ha₃.2]
  have hvB : padicValNat p (b₁ * b₂ * b₃) =
      (if b₁ = p then 1 else 0) + (if b₂ = p then 1 else 0) + (if b₃ = p then 1 else 0) := by
    rw [padicValNat.mul (Nat.mul_pos hb₁.1 hb₂.1).ne' hb₃.1.ne',
      padicValNat.mul hb₁.1.ne' hb₂.1.ne',
      hval b₁ hb₁.1 hb₁.2, hval b₂ hb₂.1 hb₂.2, hval b₃ hb₃.1 hb₃.2]
  rw [count_triple, count_triple, ← hvA, ← hvB, hprod]

lemma cross_eq_1 {p v z y : ℕ} (hp : p.Prime)
    (hv0 : 0 < v) (hvp : v < p) (hz0 : 0 < z) (hzp : z < p) (hy0 : 0 < y) (hyp : y < p)
    (heq : v * z = (p - v) * y) :
    y = v ∧ z = p - v := by
  have hmul : v * (z + y) = p * y := by
    calc v * (z + y) = v * z + v * y := by ring
      _ = (p - v) * y + v * y := by rw [heq]
      _ = (p - v + v) * y := by ring
      _ = p * y := by rw [Nat.sub_add_cancel hvp.le]
  have hdvd : p ∣ v * (z + y) := ⟨y, hmul⟩
  have hnv : ¬ p ∣ v := fun hd => by have := Nat.le_of_dvd hv0 hd; omega
  have hdy : p ∣ z + y := (hp.dvd_mul.mp hdvd).resolve_left hnv
  rcases hdy with ⟨k, hk⟩
  have hk1 : k = 1 := by
    have hlt : k * p < 2 * p := by rw [mul_comm, ← hk]; omega
    have hk0 : 0 < k := by
      by_contra hk0'
      have : k = 0 := by omega
      subst this; omega
    nlinarith [hp.pos]
  have hzy : z + y = p := by rw [hk, hk1, mul_one]
  have hvp_eq : v * p = p * y := by
    calc v * p = v * (z + y) := by rw [hzy]
      _ = p * y := hmul
  have hy_eq : y = v := by
    have : p * v = p * y := by linarith
    exact (Nat.mul_left_cancel hp.pos this).symm
  exact ⟨hy_eq, by omega⟩

lemma cross_eq_2 {p u w z : ℕ} (hp : p.Prime)
    (hu0 : 0 < u) (_hup : u < p) (hw0 : 0 < w) (hwp : w < p) (_hz0 : 0 < z) (hzu : z < u)
    (heq : u * (p - w) = z * w) :
    w = u ∧ z = p - u := by
  have hmul : (z + u) * w = p * u := by
    calc (z + u) * w = z * w + u * w := by ring
      _ = u * (p - w) + u * w := by rw [← heq]
      _ = u * (p - w + w) := by ring
      _ = u * p := by rw [Nat.sub_add_cancel hwp.le]
      _ = p * u := mul_comm _ _
  have hdvd : p ∣ (z + u) * w := ⟨u, hmul⟩
  have hnw : ¬ p ∣ w := fun hd => by have := Nat.le_of_dvd hw0 hd; omega
  have hdzu : p ∣ z + u := (hp.dvd_mul.mp hdvd).resolve_right hnw
  rcases hdzu with ⟨k, hk⟩
  have hk1 : k = 1 := by
    have hlt : k * p < 2 * p := by rw [mul_comm, ← hk]; omega
    have hk0 : 0 < k := by
      by_contra hk0'
      have : k = 0 := by omega
      subst this; omega
    nlinarith [hp.pos]
  have hzu_eq : z + u = p := by rw [hk, hk1, mul_one]
  have hpw : p * w = p * u := by rw [hzu_eq] at hmul; exact hmul
  have hw_eq : w = u := Nat.mul_left_cancel hp.pos hpw
  exact ⟨hw_eq, by omega⟩

def InjOnProd (M : Multiset (Multiset ℕ)) : Prop :=
  ∀ P ∈ M, ∀ Q ∈ M, P.prod = Q.prod → P = Q

lemma step_from_cube {p : ℕ} {M₁ : Multiset (Multiset ℕ)}
    (hstep : Step {{p, p, p}} M₁) :
    ∃ u v : ℕ, 0 < u ∧ u < p ∧ 0 < v ∧ v < p ∧ u + v = p ∧
      M₁ = {{u, p, p}, {v, p, p}} := by
  rcases hstep with ⟨P, hPM, a, haP, r, hr0, hra, rfl⟩
  rw [Multiset.mem_singleton] at hPM
  subst hPM
  rw [mem_triple] at haP
  have hap : a = p := by rcases haP with rfl | rfl | rfl <;> rfl
  subst hap
  have her : ({({a, a, a} : Multiset ℕ)} : Multiset (Multiset ℕ)).erase {a, a, a} = 0 :=
    Multiset.erase_singleton _
  have he : ({a, a, a} : Multiset ℕ).erase a = {a, a} := erase_triple_left a a a
  rw [her, zero_add, he]
  exact ⟨r, a - r, hr0, hra, by omega, by omega, by omega, rfl⟩

lemma step_pair_cases {p u v : ℕ}
    (hu0 : 0 < u) (hup : u < p) (hv0 : 0 < v) (hvp : v < p) (huv : u + v = p)
    {M₂ : Multiset (Multiset ℕ)} (hstep : Step {{u, p, p}, {v, p, p}} M₂) :
    (∃ a b c : ℕ, 0 < a ∧ a < p ∧ 0 < b ∧ b < p ∧ 0 < c ∧ c < p ∧
      M₂ = {{a, p, p}, {b, p, p}, {c, p, p}}) ∨
    (∃ u' v' y : ℕ, 0 < u' ∧ u' < p ∧ 0 < v' ∧ v' < p ∧ u' + v' = p ∧ 0 < y ∧ y < p ∧
      M₂ = {{v', p, p}, {u', y, p}, {u', p - y, p}}) := by
  rcases hstep with ⟨P, hPM, a, haP, r, hr0, hra, rfl⟩
  have h1 : ∀ u₀ v₀, 0 < u₀ → u₀ < p → 0 < v₀ → v₀ < p → u₀ + v₀ = p →
      a ∈ ({u₀, p, p} : Multiset ℕ) → 0 < r → r < a →
      (∃ a₁ b₁ c₁ : ℕ, 0 < a₁ ∧ a₁ < p ∧ 0 < b₁ ∧ b₁ < p ∧ 0 < c₁ ∧ c₁ < p ∧
        ({({v₀, p, p} : Multiset ℕ)} +
          {(({u₀, p, p} : Multiset ℕ).erase a).cons r,
           (({u₀, p, p} : Multiset ℕ).erase a).cons (a - r)}) =
          ({{a₁, p, p}, {b₁, p, p}, {c₁, p, p}} : Multiset (Multiset ℕ))) ∨
      (∃ u' v' y : ℕ, 0 < u' ∧ u' < p ∧ 0 < v' ∧ v' < p ∧ u' + v' = p ∧ 0 < y ∧ y < p ∧
        ({({v₀, p, p} : Multiset ℕ)} +
          {(({u₀, p, p} : Multiset ℕ).erase a).cons r,
           (({u₀, p, p} : Multiset ℕ).erase a).cons (a - r)}) =
          ({{v', p, p}, {u', y, p}, {u', p - y, p}} : Multiset (Multiset ℕ))) := by
    intro u₀ v₀ hu₀ hup₀ hv₀ hvp₀ huv₀ ha hr₀ hra₀
    rw [mem_triple] at ha
    rcases ha with rfl | ha_eq | ha_eq
    · refine Or.inl ⟨v₀, r, a - r, hv₀, hvp₀, hr₀, by omega, by omega, by omega, ?_⟩
      rw [erase_triple_left, Multiset.singleton_add]
      rfl
    · refine Or.inr ⟨u₀, v₀, r, hu₀, hup₀, hv₀, hvp₀, huv₀, hr₀, ha_eq ▸ hra₀, ?_⟩
      rw [ha_eq, erase_triple_mid hup₀.ne', cons_pair_swap r u₀ p,
        cons_pair_swap (p - r) u₀ p, Multiset.singleton_add]
      rfl
    · refine Or.inr ⟨u₀, v₀, r, hu₀, hup₀, hv₀, hvp₀, huv₀, hr₀, ha_eq ▸ hra₀, ?_⟩
      rw [ha_eq, erase_triple_mid hup₀.ne', cons_pair_swap r u₀ p,
        cons_pair_swap (p - r) u₀ p, Multiset.singleton_add]
      rfl
  rcases pair_split hPM with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · rw [he]
    exact h1 u v hu0 hup hv0 hvp huv haP hr0 hra
  · rw [he]
    exact h1 v u hv0 hvp hu0 hup (by omega) haP hr0 hra

lemma prod_two_p_eq {p x y : ℕ} (hp : p.Prime)
    (hprod : ({x, p, p} : Multiset ℕ).prod = ({y, p, p} : Multiset ℕ).prod) : x = y := by
  rw [prod_triple, prod_triple] at hprod
  exact Nat.mul_right_cancel (Nat.mul_pos hp.pos hp.pos) (by linarith)

lemma prod_two_p_ne_one_p {p x y z : ℕ} (hp : p.Prime)
    (hx0 : 0 < x) (hxp : x < p) (hy0 : 0 < y) (hyp : y < p) (hz0 : 0 < z) (hzp : z < p) :
    ({x, p, p} : Multiset ℕ).prod ≠ ({y, z, p} : Multiset ℕ).prod := by
  intro hprod
  rw [prod_triple, prod_triple] at hprod
  have hc := prod_eq_count_dvd hp ⟨hx0, hxp.le⟩ ⟨hp.pos, le_rfl⟩ ⟨hp.pos, le_rfl⟩
    ⟨hy0, hyp.le⟩ ⟨hz0, hzp.le⟩ ⟨hp.pos, le_rfl⟩ hprod
  rw [count_triple, count_triple] at hc
  simp [hxp.ne, hyp.ne, hzp.ne] at hc

lemma prod_pos_p_ne_zero_p {p a b c x y z : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hap : a ≤ p) (hb0 : 0 < b) (hbp : b ≤ p) (hc0 : 0 < c) (hcp : c = p)
    (hx0 : 0 < x) (hxp : x < p) (hy0 : 0 < y) (hyp : y < p) (hz0 : 0 < z) (hzp : z < p) :
    ({a, b, c} : Multiset ℕ).prod ≠ ({x, y, z} : Multiset ℕ).prod := by
  intro hprod
  rw [prod_triple, prod_triple] at hprod
  have hc := prod_eq_count_dvd hp ⟨ha0, hap⟩ ⟨hb0, hbp⟩ ⟨hc0, hcp.le⟩
    ⟨hx0, hxp.le⟩ ⟨hy0, hyp.le⟩ ⟨hz0, hzp.le⟩ hprod
  rw [count_triple, count_triple] at hc
  simp [hcp, hxp.ne, hyp.ne, hzp.ne] at hc

lemma prod_first_p_eq {p t x y : ℕ} (hp : 0 < p) (ht : 0 < t)
    (hprod : ({t, x, p} : Multiset ℕ).prod = ({t, y, p} : Multiset ℕ).prod) : x = y := by
  rw [prod_triple, prod_triple] at hprod
  have htxy : t * x = t * y := Nat.mul_right_cancel hp hprod
  exact Nat.mul_left_cancel ht htxy

lemma prod_first_two_eq {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hprod : ({a, b, x} : Multiset ℕ).prod = ({a, b, y} : Multiset ℕ).prod) : x = y := by
  rw [prod_triple, prod_triple] at hprod
  exact Nat.mul_left_cancel (Nat.mul_pos ha hb) hprod

lemma prod_last_two_eq {x y b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hprod : ({x, b, c} : Multiset ℕ).prod = ({y, b, c} : Multiset ℕ).prod) : x = y := by
  rw [prod_triple, prod_triple] at hprod
  have : x * (b * c) = y * (b * c) := by linarith
  exact Nat.mul_right_cancel (Nat.mul_pos hb hc) this

lemma inj_from_2A {p a b c : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    {M₃ : Multiset (Multiset ℕ)} (hstep : Step {{a, p, p}, {b, p, p}, {c, p, p}} M₃) :
    InjOnProd M₃ := by
  rcases hstep with ⟨P, hPM, s, hsP, r, hr0, hrs, rfl⟩
  have hcase : ∀ t t₁ t₂ : ℕ, 0 < t → t < p → 0 < t₁ → t₁ < p → 0 < t₂ → t₂ < p →
      s ∈ ({t, p, p} : Multiset ℕ) → 0 < r → r < s →
      InjOnProd ({({t₁, p, p} : Multiset ℕ), {t₂, p, p}} +
        {(({t, p, p} : Multiset ℕ).erase s).cons r,
         (({t, p, p} : Multiset ℕ).erase s).cons (s - r)}) := by
    intro t t₁ t₂ ht0 htp ht10 ht1p ht20 ht2p hs hr₀ hrs₀
    have hp_sub : s = p → r < p →
        InjOnProd ({({t₁, p, p} : Multiset ℕ), {t₂, p, p}} +
          {(({t, p, p} : Multiset ℕ).erase p).cons r,
           (({t, p, p} : Multiset ℕ).erase p).cons (p - r)}) := by
      intro hs_eq hrp
      rw [erase_triple_mid htp.ne', cons_pair_swap r t p, cons_pair_swap (p - r) t p]
      intro P hP Q hQ hprod
      rw [mem_pair_add_pair] at hP hQ
      rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl
      · rfl
      · exact congrArg (fun x => ({x, p, p} : Multiset ℕ)) (prod_two_p_eq hp hprod)
      · exact absurd hprod (prod_two_p_ne_one_p hp ht10 ht1p ht0 htp hr₀ hrp)
      · exact absurd hprod (prod_two_p_ne_one_p hp ht10 ht1p ht0 htp (by omega) (by omega))
      · exact congrArg (fun x => ({x, p, p} : Multiset ℕ)) (prod_two_p_eq hp hprod)
      · rfl
      · exact absurd hprod (prod_two_p_ne_one_p hp ht20 ht2p ht0 htp hr₀ hrp)
      · exact absurd hprod (prod_two_p_ne_one_p hp ht20 ht2p ht0 htp (by omega) (by omega))
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp ht10 ht1p ht0 htp hr₀ hrp)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp ht20 ht2p ht0 htp hr₀ hrp)
      · rfl
      · exact congrArg (fun x => ({t, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos ht0 hprod)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp ht10 ht1p ht0 htp (by omega) (by omega))
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp ht20 ht2p ht0 htp (by omega) (by omega))
      · exact congrArg (fun x => ({t, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos ht0 hprod)
      · rfl
    rcases triple_erase_mem hs with ⟨hs_eq, _⟩ | ⟨hs_eq, _⟩ | ⟨hs_eq, _⟩
    · rw [hs_eq, erase_triple_left]
      intro P hP Q hQ hprod
      rw [mem_pair_add_pair] at hP hQ
      rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl
      all_goals exact congrArg (fun x => ({x, p, p} : Multiset ℕ)) (prod_two_p_eq hp hprod)
    · rw [hs_eq]; exact hp_sub hs_eq (hs_eq ▸ hrs₀)
    · rw [hs_eq]; exact hp_sub hs_eq (hs_eq ▸ hrs₀)
  rcases triple_erase_mem hPM with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
  · rw [he]; exact hcase a b c ha0 hap hb0 hbp hc0 hcp hsP hr0 hrs
  · rw [he]; exact hcase b a c hb0 hbp ha0 hap hc0 hcp hsP hr0 hrs
  · rw [he]; exact hcase c a b hc0 hcp ha0 hap hb0 hbp hsP hr0 hrs

lemma inj_from_2B {p u v y : ℕ} (hp : p.Prime)
    (hu0 : 0 < u) (hup : u < p) (hv0 : 0 < v) (hvp : v < p) (huv : u + v = p)
    (hy0 : 0 < y) (hyp : y < p)
    {M₃ : Multiset (Multiset ℕ)} (hstep : Step {{v, p, p}, {u, y, p}, {u, p - y, p}} M₃) :
    InjOnProd M₃ := by
  rcases hstep with ⟨P, hPM, s, hsP, r, hr0, hrs, rfl⟩
  have hBC : ∀ y₀, 0 < y₀ → y₀ < p → s ∈ ({u, y₀, p} : Multiset ℕ) →
      InjOnProd ({({v, p, p} : Multiset ℕ), {u, p - y₀, p}} +
        {(({u, y₀, p} : Multiset ℕ).erase s).cons r,
         (({u, y₀, p} : Multiset ℕ).erase s).cons (s - r)}) := by
    intro y₀ hy₀0 hy₀p hs
    have hpy0 : 0 < p - y₀ := by omega
    have hpyp : p - y₀ < p := by omega
    rcases triple_erase_mem hs with ⟨hs_eq, he⟩ | ⟨hs_eq, he⟩ | ⟨hs_eq, he⟩
    · rw [he]
      have hrs_u : r < u := hs_eq ▸ hrs
      have hru : 0 < u - r := by omega
      have hrup : u - r < u := by omega
      have hcross : ∀ z, 0 < z → z < u →
          ({u, p - y₀, p} : Multiset ℕ).prod = ({z, y₀, p} : Multiset ℕ).prod →
          ({u, p - y₀, p} : Multiset ℕ) = {z, y₀, p} := by
        intro z hz0 hzu hprod
        rw [prod_triple, prod_triple] at hprod
        have heq : u * (p - y₀) = z * y₀ := Nat.mul_right_cancel hp.pos hprod
        rcases cross_eq_2 hp hu0 hup hy₀0 hy₀p hz0 hzu heq with ⟨rfl, rfl⟩
        exact triple_swap_12 y₀ (p - y₀) p
      rw [hs_eq]
      intro P hP Q hQ hprod
      rw [mem_pair_add_pair] at hP hQ
      rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hprod (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hpy0 hpyp)
      · exact absurd hprod (prod_two_p_ne_one_p hp hv0 hvp hr0 (lt_trans hrs_u hup) hy₀0 hy₀p)
      · exact absurd hprod (prod_two_p_ne_one_p hp hv0 hvp hru (lt_trans hrup hup) hy₀0 hy₀p)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hpy0 hpyp)
      · rfl
      · exact hcross r hr0 hrs_u hprod
      · exact hcross (u - r) hru hrup hprod
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hv0 hvp hr0 (lt_trans hrs_u hup) hy₀0 hy₀p)
      · exact (hcross r hr0 hrs_u hprod.symm).symm
      · rfl
      · exact congrArg (fun x => ({x, y₀, p} : Multiset ℕ)) (prod_last_two_eq hy₀0 hp.pos hprod)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hv0 hvp hru (lt_trans hrup hup) hy₀0 hy₀p)
      · exact (hcross (u - r) hru hrup hprod.symm).symm
      · exact congrArg (fun x => ({x, y₀, p} : Multiset ℕ)) (prod_last_two_eq hy₀0 hp.pos hprod)
      · rfl
    · rw [he]
      have hrs_y : r < y₀ := hs_eq ▸ hrs
      rw [hs_eq, cons_pair_swap r u p, cons_pair_swap (y₀ - r) u p]
      intro P hP Q hQ hprod
      rw [mem_pair_add_pair] at hP hQ
      rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hprod (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hpy0 hpyp)
      · exact absurd hprod (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hr0 (lt_trans hrs_y hy₀p))
      · exact absurd hprod (prod_two_p_ne_one_p hp hv0 hvp hu0 hup (by omega) (by omega))
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hpy0 hpyp)
      · rfl
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hr0 (lt_trans hrs_y hy₀p))
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · rfl
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hv0 hvp hu0 hup (by omega) (by omega))
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · rfl
    · rw [he]
      have hrs_p : r < p := hs_eq ▸ hrs
      have hsr0 : 0 < p - r := by omega
      have hsrp : p - r < p := by omega
      rw [hs_eq]
      intro P hP Q hQ hprod
      rw [mem_pair_add_pair] at hP hQ
      rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hprod (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hpy0 hpyp)
      · exact absurd hprod (prod_pos_p_ne_zero_p hp hv0 hvp.le hp.pos le_rfl hp.pos rfl
          hr0 hrs_p hu0 hup hy₀0 hy₀p)
      · exact absurd hprod (prod_pos_p_ne_zero_p hp hv0 hvp.le hp.pos le_rfl hp.pos rfl
          hsr0 hsrp hu0 hup hy₀0 hy₀p)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hv0 hvp hu0 hup hpy0 hpyp)
      · rfl
      · exact absurd hprod (prod_pos_p_ne_zero_p hp hu0 hup.le hpy0 hpyp.le hp.pos rfl
          hr0 hrs_p hu0 hup hy₀0 hy₀p)
      · exact absurd hprod (prod_pos_p_ne_zero_p hp hu0 hup.le hpy0 hpyp.le hp.pos rfl
          hsr0 hsrp hu0 hup hy₀0 hy₀p)
      · exact absurd hprod.symm (prod_pos_p_ne_zero_p hp hv0 hvp.le hp.pos le_rfl hp.pos rfl
          hr0 hrs_p hu0 hup hy₀0 hy₀p)
      · exact absurd hprod.symm (prod_pos_p_ne_zero_p hp hu0 hup.le hpy0 hpyp.le hp.pos rfl
          hr0 hrs_p hu0 hup hy₀0 hy₀p)
      · rfl
      · exact congrArg (fun x => ({x, u, y₀} : Multiset ℕ)) (prod_last_two_eq hu0 hy₀0 hprod)
      · exact absurd hprod.symm (prod_pos_p_ne_zero_p hp hv0 hvp.le hp.pos le_rfl hp.pos rfl
          hsr0 hsrp hu0 hup hy₀0 hy₀p)
      · exact absurd hprod.symm (prod_pos_p_ne_zero_p hp hu0 hup.le hpy0 hpyp.le hp.pos rfl
          hsr0 hsrp hu0 hup hy₀0 hy₀p)
      · exact congrArg (fun x => ({x, u, y₀} : Multiset ℕ)) (prod_last_two_eq hu0 hy₀0 hprod)
      · rfl
  rcases triple_erase_mem hPM with ⟨hP_eq, he⟩ | ⟨hP_eq, he⟩ | ⟨hP_eq, he⟩
  · rw [he, hP_eq]
    have hsP_v : s ∈ ({v, p, p} : Multiset ℕ) := hP_eq ▸ hsP
    have hpy0 : 0 < p - y := by omega
    have hpyp : p - y < p := by omega
    have hp_sub : s = p → ({v, p, p} : Multiset ℕ).erase s = {v, p} →
        InjOnProd ({({u, y, p} : Multiset ℕ), {u, p - y, p}} +
          {(({v, p, p} : Multiset ℕ).erase s).cons r,
           (({v, p, p} : Multiset ℕ).erase s).cons (s - r)}) := by
      intro hs_eq heP
      rw [heP, hs_eq, cons_pair_swap r v p, cons_pair_swap (p - r) v p]
      have hrs_p : r < p := hs_eq ▸ hrs
      have hcross : ∀ a₁ b₁, 0 < a₁ → a₁ < p → 0 < b₁ → b₁ < p →
          ({u, a₁, p} : Multiset ℕ).prod = ({v, b₁, p} : Multiset ℕ).prod →
          ({u, a₁, p} : Multiset ℕ) = {v, b₁, p} := by
        intro a₁ b₁ ha₁0 ha₁p hb₁0 hb₁p hprod
        rw [prod_triple, prod_triple] at hprod
        have heq : v * b₁ = (p - v) * a₁ := by
          have h1 : u * a₁ = v * b₁ := Nat.mul_right_cancel hp.pos hprod
          have h2 : u = p - v := by omega
          rw [h2] at h1
          exact h1.symm
        rcases cross_eq_1 hp hv0 hvp hb₁0 hb₁p ha₁0 ha₁p heq with ⟨ha₁_eq, hb₁_eq⟩
        rw [ha₁_eq, hb₁_eq]
        have huv' : p - v = u := by omega
        rw [huv']
        exact triple_swap_12 u v p
      intro P hP Q hQ hprod
      rw [mem_pair_add_pair] at hP hQ
      rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl
      · rfl
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · exact hcross y r hy0 hyp hr0 hrs_p hprod
      · exact hcross y (p - r) hy0 hyp (by omega) (by omega) hprod
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · rfl
      · exact hcross (p - y) r hpy0 hpyp hr0 hrs_p hprod
      · exact hcross (p - y) (p - r) hpy0 hpyp (by omega) (by omega) hprod
      · exact (hcross y r hy0 hyp hr0 hrs_p hprod.symm).symm
      · exact (hcross (p - y) r hpy0 hpyp hr0 hrs_p hprod.symm).symm
      · rfl
      · exact congrArg (fun x => ({v, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hv0 hprod)
      · exact (hcross y (p - r) hy0 hyp (by omega) (by omega) hprod.symm).symm
      · exact (hcross (p - y) (p - r) hpy0 hpyp (by omega) (by omega) hprod.symm).symm
      · exact congrArg (fun x => ({v, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hv0 hprod)
      · rfl
    rcases triple_erase_mem hsP_v with ⟨hs_eq, heP⟩ | ⟨hs_eq, heP⟩ | ⟨hs_eq, heP⟩
    · rw [heP]
      have hrs_v : r < v := hs_eq ▸ hrs
      rw [hs_eq]
      intro P hP Q hQ hprod
      rw [mem_pair_add_pair] at hP hQ
      rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl
      · rfl
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hr0 (lt_trans hrs_v hvp) hu0 hup hy0 hyp)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp (by omega) (by omega) hu0 hup hy0 hyp)
      · exact congrArg (fun x => ({u, x, p} : Multiset ℕ)) (prod_first_p_eq hp.pos hu0 hprod)
      · rfl
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp hr0 (lt_trans hrs_v hvp) hu0 hup hpy0 hpyp)
      · exact absurd hprod.symm (prod_two_p_ne_one_p hp (by omega) (by omega) hu0 hup hpy0 hpyp)
      · exact absurd hprod (prod_two_p_ne_one_p hp hr0 (lt_trans hrs_v hvp) hu0 hup hy0 hyp)
      · exact absurd hprod (prod_two_p_ne_one_p hp hr0 (lt_trans hrs_v hvp) hu0 hup hpy0 hpyp)
      · rfl
      · exact congrArg (fun x => ({x, p, p} : Multiset ℕ)) (prod_two_p_eq hp hprod)
      · exact absurd hprod (prod_two_p_ne_one_p hp (by omega) (by omega) hu0 hup hy0 hyp)
      · exact absurd hprod (prod_two_p_ne_one_p hp (by omega) (by omega) hu0 hup hpy0 hpyp)
      · exact congrArg (fun x => ({x, p, p} : Multiset ℕ)) (prod_two_p_eq hp hprod)
      · rfl
    · exact hp_sub hs_eq heP
    · exact hp_sub hs_eq heP
  · rw [he, hP_eq]
    exact hBC y hy0 hyp (hP_eq ▸ hsP)
  · rw [he, hP_eq]
    have hpyy : p - (p - y) = y := Nat.sub_sub_self hyp.le
    have hsP' : s ∈ ({u, p - y, p} : Multiset ℕ) := hP_eq ▸ hsP
    have hres := hBC (p - y) (by omega) (by omega) hsP'
    rwa [hpyy] at hres

lemma ways_inj {p : ℕ} (hp : p.Prime) {S : Finset (Multiset ℕ)} (hS : S ∈ Ways p) :
    Set.InjOn (fun P : Multiset ℕ => P.prod) (S : Set (Multiset ℕ)) := by
  rcases hS with ⟨hcard, hrtg⟩
  have hcard1 : ({{p, p, p}} : Multiset (Multiset ℕ)).card = 1 := rfl
  rcases rtg_three_steps hcard1 hcard hrtg with ⟨M₁, M₂, h01, h12, h23⟩
  rcases step_from_cube h01 with ⟨u, v, hu0, hup, hv0, hvp, huv, rfl⟩
  have hinj : InjOnProd S.val := by
    rcases step_pair_cases hu0 hup hv0 hvp huv h12 with
      ⟨a, b, c, ha0, hap, hb0, hbp, hc0, hcp, rfl⟩ |
      ⟨u', v', y, hu'0, hu'p, hv'0, hv'p, huv', hy0, hyp, rfl⟩
    · exact inj_from_2A hp ha0 hap hb0 hbp hc0 hcp h23
    · exact inj_from_2B hp hu'0 hu'p hv'0 hv'p huv' hy0 hyp h23
  intro P hP Q hQ hprod
  exact hinj P (Finset.mem_val.mpr hP) Q (Finset.mem_val.mpr hQ) hprod

theorem main : ∀ p : ℕ, p.Prime → A385580 p = A384311 p := by
  intro p hp
  unfold A385580 A384311
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  exact ways_inj hp

end A385580Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a385580.main := @A385580Proof.main
