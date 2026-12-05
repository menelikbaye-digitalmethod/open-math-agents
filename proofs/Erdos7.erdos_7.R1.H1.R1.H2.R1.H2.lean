import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1_H2_R1

namespace Erdos7MB

namespace HN

def gfac (q : ℕ) : ℚ := 1 + 4 * (3 * (q : ℚ) - 1) / (3 * ((q : ℚ) - 1) ^ 2)

def costAux : List ℕ → ℚ → ℚ
  | [], _ => 0
  | q :: rest, C => 4 * C / (3 * ((q : ℚ) - 1) ^ 2) + costAux rest (C * gfac q)

theorem pow_card_primes_Ioc_lt (n : ℕ) (hn : n ≠ 0) :
    n ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card < 4 ^ n := by
  have hdvd : (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ Nat.centralBinom n := by
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.1 hp).2.prime) (fun p hp => ?_)
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have h := hp.2.dvd_choose_add hp.1.1 hp.1.1 (by omega)
    rwa [← two_mul] at h
  have hpow : n ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
      ≤ ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1.le)
  exact lt_of_le_of_lt (hpow.trans (Nat.le_of_dvd (Nat.centralBinom_pos n) hdvd))
    (Nat.centralBinom_lt_four_pow hn)

theorem card_primes_dyadic_mul_lt (k : ℕ) :
    ((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card * k < 2 ^ (k + 1) := by
  have h := pow_card_primes_Ioc_lt (2 ^ k) (pow_ne_zero k (by norm_num))
  have h4 : (4 : ℕ) ^ (2 ^ k) = 2 ^ (2 ^ (k + 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ']
  rw [← pow_succ', ← pow_mul, h4] at h
  rw [mul_comm]
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

theorem length_mul_lt_of_dyadic (k : ℕ) (L : List ℕ) (hs : L.Pairwise (· < ·))
    (hL : ∀ q ∈ L, q.Prime ∧ 2 ^ k < q ∧ q ≤ 2 ^ (k + 1)) : L.length * k < 2 ^ (k + 1) := by
  have hnd : L.Nodup := hs.imp (fun h => ne_of_lt h)
  have hsub : L.toFinset ⊆ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime := by
    intro q hq
    have h := hL q (List.mem_toFinset.1 hq)
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h.2.1, h.2.2⟩, h.1⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hc
  exact lt_of_le_of_lt (Nat.mul_le_mul_right k hc) (card_primes_dyadic_mul_lt k)

namespace Tail

def tg (k : ℕ) : ℚ := (4 / 3) * (3 * 2 ^ k + 2) / 4 ^ k

def tr (k : ℕ) : ℚ := 1 / (3 * 2 ^ k + 2)

def tx (k : ℕ) : ℚ := (8 + 16 / (3 * 2 ^ k)) / k

def tb (m k : ℕ) : ℚ := 1 / (1 - tx k / m) ^ m

def tT (m : ℕ) : ℕ → ℕ → ℚ
  | 0, k => (1 / 3) * (tb m k - 1) / (1 - tb m k / 2) / 2 ^ k
  | J + 1, k => tr k * (tb m k - 1) + tb m k * tT m J (k + 1)

def TailOK (k U : ℕ) (T : ℚ) : Prop :=
  ∀ L : List ℕ, L.Pairwise (· < ·) → (∀ q ∈ L, q.Prime ∧ 2 ^ k < q ∧ q ≤ U) → costAux L 1 ≤ T

theorem costAux_nil (C : ℚ) : costAux [] C = 0 := rfl

theorem costAux_cons (q : ℕ) (L : List ℕ) (C : ℚ) :
    costAux (q :: L) C = 4 * C / (3 * ((q : ℚ) - 1) ^ 2) + costAux L (C * gfac q) := rfl

theorem costAux_scale : ∀ (L : List ℕ) (C : ℚ), costAux L C = C * costAux L 1
  | [], C => by rw [costAux_nil, costAux_nil, mul_zero]
  | q :: L, C => by
      rw [costAux_cons, costAux_cons, costAux_scale L (C * gfac q), costAux_scale L (1 * gfac q)]
      ring

theorem costAux_append : ∀ (L₁ L₂ : List ℕ) (C : ℚ),
    costAux (L₁ ++ L₂) C = costAux L₁ C + costAux L₂ (C * (L₁.map gfac).prod)
  | [], L₂, C => by simp [costAux_nil]
  | q :: L₁, L₂, C => by
      rw [List.cons_append, costAux_cons, costAux_cons, costAux_append L₁ L₂ (C * gfac q),
        List.map_cons, List.prod_cons, mul_assoc C (gfac q), add_assoc]

theorem sub_one_ge (k q : ℕ) (h : 2 ^ k < q) : (2 : ℚ) ^ k ≤ (q : ℚ) - 1 := by
  have h1 : 2 ^ k + 1 ≤ q := h
  have h2 : ((2 ^ k + 1 : ℕ) : ℚ) ≤ (q : ℚ) := by exact_mod_cast h1
  push_cast at h2
  linarith

theorem four_pow (k : ℕ) : (4 : ℚ) ^ k = ((2 : ℚ) ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem tg_nonneg (k : ℕ) : 0 ≤ tg k := by
  unfold tg
  positivity

theorem tr_nonneg (k : ℕ) : 0 ≤ tr k := by
  unfold tr
  positivity

theorem tx_nonneg (k : ℕ) : 0 ≤ tx k := by
  unfold tx
  positivity

theorem tr_mul_tg (k : ℕ) : tr k * tg k = 4 / (3 * ((2 : ℚ) ^ k) ^ 2) := by
  have hs : (0 : ℚ) < 2 ^ k := by positivity
  unfold tr tg
  rw [four_pow]
  field_simp

theorem cost_le (k q : ℕ) (h : 2 ^ k < q) : 4 / (3 * ((q : ℚ) - 1) ^ 2) ≤ tr k * tg k := by
  have hs : (0 : ℚ) < 2 ^ k := by positivity
  rw [tr_mul_tg]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (sub_one_ge k q h) 2) (by norm_num))

theorem one_le_gfac (k q : ℕ) (h : 2 ^ k < q) : 1 ≤ gfac q := by
  have hs : (0 : ℚ) < 2 ^ k := by positivity
  have ht := sub_one_ge k q h
  unfold gfac
  have : 0 ≤ 4 * (3 * (q : ℚ) - 1) / (3 * ((q : ℚ) - 1) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

theorem gfac_le (k q : ℕ) (h : 2 ^ k < q) : gfac q ≤ 1 + tg k := by
  have hs : (0 : ℚ) < 2 ^ k := by positivity
  have ht := sub_one_ge k q h
  have ht0 : (0 : ℚ) < (q : ℚ) - 1 := lt_of_lt_of_le hs ht
  unfold gfac tg
  rw [four_pow]
  have key : 4 * (3 * (q : ℚ) - 1) / (3 * ((q : ℚ) - 1) ^ 2)
      ≤ (4 / 3) * (3 * 2 ^ k + 2) / ((2 : ℚ) ^ k) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg ht0.le hs.le) (sub_nonneg.2 ht),
      mul_nonneg (sub_nonneg.2 ht) (add_nonneg ht0.le hs.le)]
  linarith

theorem block_prod (k : ℕ) : ∀ B : List ℕ, (∀ q ∈ B, 2 ^ k < q) →
    0 ≤ (B.map gfac).prod ∧ (B.map gfac).prod ≤ (1 + tg k) ^ B.length
  | [], _ => by simp
  | q :: B, h => by
      have hq := h q (List.mem_cons.2 (Or.inl rfl))
      have ih := block_prod k B (fun x hx => h x (List.mem_cons.2 (Or.inr hx)))
      have h1 := one_le_gfac k q hq
      have h2 := gfac_le k q hq
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact ⟨mul_nonneg (by linarith) ih.1, mul_le_mul h2 ih.2 ih.1 (by linarith)⟩

theorem block_cost (k : ℕ) : ∀ (B : List ℕ) (C : ℚ), 0 ≤ C → (∀ q ∈ B, 2 ^ k < q) →
    costAux B C ≤ C * (tr k * ((1 + tg k) ^ B.length - 1))
  | [], C, _, _ => by simp [costAux_nil]
  | q :: B, C, hC, h => by
      have hq := h q (List.mem_cons.2 (Or.inl rfl))
      have h1 := one_le_gfac k q hq
      have h2 := gfac_le k q hq
      have hg := tg_nonneg k
      have ih := block_cost k B (C * gfac q) (mul_nonneg hC (by linarith))
        (fun x hx => h x (List.mem_cons.2 (Or.inr hx)))
      have hu : 0 ≤ tr k * ((1 + tg k) ^ B.length - 1) :=
        mul_nonneg (tr_nonneg k) (sub_nonneg.2 (one_le_pow₀ (by linarith)))
      have a1 : 4 * C / (3 * ((q : ℚ) - 1) ^ 2) ≤ tr k * tg k * C := by
        rw [show 4 * C / (3 * ((q : ℚ) - 1) ^ 2) = 4 / (3 * ((q : ℚ) - 1) ^ 2) * C by ring]
        exact mul_le_mul_of_nonneg_right (cost_le k q hq) hC
      have a2 : C * gfac q * (tr k * ((1 + tg k) ^ B.length - 1))
          ≤ C * (1 + tg k) * (tr k * ((1 + tg k) ^ B.length - 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) hu
      have e : C * (tr k * ((1 + tg k) ^ (B.length + 1) - 1))
          = tr k * tg k * C + C * (1 + tg k) * (tr k * ((1 + tg k) ^ B.length - 1)) := by ring
      rw [costAux_cons, List.length_cons, e]
      linarith

theorem pow_le_one_div (h : ℚ) (n : ℕ) (h0 : 0 ≤ h) (h1 : (n : ℚ) * h < 1) :
    (1 + h) ^ n ≤ 1 / (1 - n * h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hh : h ≤ 1 := by nlinarith
  have hb : 1 + (n : ℚ) * (-h) ≤ (1 + -h) ^ n := one_add_mul_le_pow (by linarith) n
  rw [le_div_iff₀ (by linarith)]
  calc (1 + h) ^ n * (1 - n * h) ≤ (1 + h) ^ n * (1 + -h) ^ n :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) n)
    _ = ((1 + h) * (1 + -h)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

theorem mul_tg_le_tx (k n : ℕ) (hk : 1 ≤ k) (hn : n * k < 2 ^ (k + 1)) :
    (n : ℚ) * tg k ≤ tx k := by
  have hs : (0 : ℚ) < 2 ^ k := by positivity
  have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
  have hnk : (n : ℚ) * k ≤ 2 * 2 ^ k := by
    have : ((n * k : ℕ) : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by exact_mod_cast hn.le
    push_cast at this
    rw [pow_succ'] at this
    exact this
  unfold tg tx
  rw [four_pow, le_div_iff₀ hk0]
  have e : (n : ℚ) * ((4 / 3) * (3 * 2 ^ k + 2) / ((2 : ℚ) ^ k) ^ 2) * k
      = ((n : ℚ) * k) * ((4 / 3) * (3 * 2 ^ k + 2) / ((2 : ℚ) ^ k) ^ 2) := by ring
  have e2 : (2 * (2 : ℚ) ^ k) * ((4 / 3) * (3 * 2 ^ k + 2) / ((2 : ℚ) ^ k) ^ 2)
      = 8 + 16 / (3 * 2 ^ k) := by
    field_simp
    ring
  rw [e, ← e2]
  exact mul_le_mul_of_nonneg_right hnk (by positivity)

theorem tb_pos_aux (m k : ℕ) (hm : 1 ≤ m) (hx : tx k < m) : 0 < 1 - tx k / m := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have : tx k / m < 1 := (div_lt_one hm0).2 hx
  linarith

theorem block_pow_le (m k n : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hx : tx k < m)
    (hn : n * k < 2 ^ (k + 1)) : (1 + tg k) ^ n ≤ tb m k := by
  have hg0 := tg_nonneg k
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hpos := tb_pos_aux m k hm hx
  have hh0 : 0 ≤ tg k / m := div_nonneg hg0 hm0.le
  have hng : (n : ℚ) * (tg k / m) ≤ tx k / m := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_tg_le_tx k n hk hn) hm0.le
  have h1 : 1 + tg k ≤ (1 + tg k / m) ^ m := by
    have h := one_add_mul_le_pow (a := tg k / m) (by linarith) m
    rwa [mul_div_cancel₀ _ hm0.ne'] at h
  have h2 : (1 + tg k / m) ^ n ≤ 1 / (1 - n * (tg k / m)) :=
    pow_le_one_div _ n hh0 (by linarith)
  have h3 : 1 / (1 - (n : ℚ) * (tg k / m)) ≤ 1 / (1 - tx k / m) :=
    one_div_le_one_div_of_le hpos (by linarith)
  calc (1 + tg k) ^ n ≤ ((1 + tg k / m) ^ m) ^ n := pow_le_pow_left₀ (by linarith) h1 n
    _ = ((1 + tg k / m) ^ n) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (1 / (1 - tx k / m)) ^ m :=
        pow_le_pow_left₀ (pow_nonneg (by linarith) n) (h2.trans h3) m
    _ = tb m k := by rw [one_div_pow]; rfl

theorem tx_anti (k k' : ℕ) (hk : 1 ≤ k) (hkk : k ≤ k') : tx k' ≤ tx k := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
  have hkk' : (k : ℚ) ≤ k' := by exact_mod_cast hkk
  have hp : (2 : ℚ) ^ k ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hkk
  unfold tx
  gcongr

theorem one_le_tb (m k : ℕ) (hm : 1 ≤ m) (hx : tx k < m) : 1 ≤ tb m k := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hpos := tb_pos_aux m k hm hx
  have h0 : 0 ≤ tx k / m := div_nonneg (tx_nonneg k) hm0.le
  exact one_le_one_div (pow_pos hpos m) (pow_le_one₀ hpos.le (by linarith))

theorem tb_anti (m k k' : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkk : k ≤ k') (hx : tx k < m) :
    tb m k' ≤ tb m k := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hpos := tb_pos_aux m k hm hx
  have h := div_le_div_of_nonneg_right (tx_anti k k' hk hkk) hm0.le
  exact one_div_le_one_div_of_le (pow_pos hpos m) (pow_le_pow_left₀ hpos.le (by linarith) m)

theorem split_at (B : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) →
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ (∀ q ∈ L₁, q ≤ B) ∧ (∀ q ∈ L₂, B < q)
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | q :: L, hs => by
      rw [List.pairwise_cons] at hs
      by_cases hq : q ≤ B
      · obtain ⟨L₁, L₂, e, h1, h2⟩ := split_at B L hs.2
        refine ⟨q :: L₁, L₂, by rw [e]; rfl, ?_, h2⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hq
        · exact h1 x hx
      · refine ⟨[], q :: L, rfl, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact not_le.1 hq
        · exact lt_trans (not_le.1 hq) (hs.1 x hx)

theorem tailOK_nonneg (k U : ℕ) (T : ℚ) (h : TailOK k U T) : 0 ≤ T := by
  have := h [] List.Pairwise.nil (by simp)
  rwa [costAux_nil] at this

theorem tailOK_of_le (k U : ℕ) (T : ℚ) (hU : U ≤ 2 ^ k) (hT : 0 ≤ T) : TailOK k U T := by
  intro L _ hL
  cases L with
  | nil => rwa [costAux_nil]
  | cons q L =>
      have h := hL q (List.mem_cons.2 (Or.inl rfl))
      exact absurd (lt_of_lt_of_le h.2.1 (h.2.2.trans hU)) (lt_irrefl _)

theorem tailOK_step (m k U : ℕ) (T : ℚ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hx : tx k < m)
    (h : TailOK (k + 1) U T) : TailOK k U (tr k * (tb m k - 1) + tb m k * T) := by
  intro L hs hL
  obtain ⟨L₁, L₂, rfl, h1, h2⟩ := split_at (2 ^ (k + 1)) L hs
  have hs' := List.pairwise_append.1 hs
  have hL₁ : ∀ q ∈ L₁, q.Prime ∧ 2 ^ k < q ∧ q ≤ 2 ^ (k + 1) := fun q hq =>
    ⟨(hL q (List.mem_append_left _ hq)).1, (hL q (List.mem_append_left _ hq)).2.1, h1 q hq⟩
  have hL₂ : ∀ q ∈ L₂, q.Prime ∧ 2 ^ (k + 1) < q ∧ q ≤ U := fun q hq =>
    ⟨(hL q (List.mem_append_right _ hq)).1, h2 q hq, (hL q (List.mem_append_right _ hq)).2.2⟩
  have hT : costAux L₂ 1 ≤ T := h L₂ hs'.2.1 hL₂
  have hT0 : 0 ≤ T := tailOK_nonneg _ _ _ h
  have hpow := block_pow_le m k L₁.length hm hk hx (length_mul_lt_of_dyadic k L₁ hs'.1 hL₁)
  have hprod := block_prod k L₁ (fun q hq => (hL₁ q hq).2.1)
  have hcost := block_cost k L₁ 1 zero_le_one (fun q hq => (hL₁ q hq).2.1)
  rw [one_mul] at hcost
  have a1 : costAux L₁ 1 ≤ tr k * (tb m k - 1) :=
    hcost.trans (mul_le_mul_of_nonneg_left (by linarith) (tr_nonneg k))
  have a2 : (L₁.map gfac).prod * costAux L₂ 1 ≤ tb m k * T :=
    (mul_le_mul_of_nonneg_left hT hprod.1).trans
      (mul_le_mul_of_nonneg_right (hprod.2.trans hpow) hT0)
  rw [costAux_append, costAux_scale L₂, one_mul]
  linarith

theorem geom_step (k : ℕ) (b β : ℚ) (hb1 : 1 ≤ b) (hbβ : b ≤ β) (hβ : β < 2) :
    tr k * (b - 1) + b * ((1 / 3) * (β - 1) / (1 - β / 2) / 2 ^ (k + 1))
      ≤ (1 / 3) * (β - 1) / (1 - β / 2) / 2 ^ k := by
  have hs : (0 : ℚ) < 2 ^ k := by positivity
  have hD : 0 < 1 - β / 2 := by linarith
  have hθ0 : 0 ≤ (1 / 3) * (β - 1) / (1 - β / 2) :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith)) hD.le
  have htr : tr k ≤ (1 / 3) / 2 ^ k := by
    unfold tr
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith
  have e1 : tr k * (b - 1) ≤ (1 / 3) / 2 ^ k * (β - 1) :=
    mul_le_mul htr (by linarith) (by linarith) (by positivity)
  have e2 : b * ((1 / 3) * (β - 1) / (1 - β / 2) / 2 ^ (k + 1))
      ≤ β * ((1 / 3) * (β - 1) / (1 - β / 2) / 2 ^ (k + 1)) :=
    mul_le_mul_of_nonneg_right hbβ (div_nonneg hθ0 (by positivity))
  have e3 : (1 / 3) / 2 ^ k * (β - 1) + β * ((1 / 3) * (β - 1) / (1 - β / 2) / 2 ^ (k + 1))
      = (1 / 3) * (β - 1) / (1 - β / 2) / 2 ^ k := by
    have hne : (2 : ℚ) - β ≠ 0 := by
      intro h0
      linarith
    rw [pow_succ]
    field_simp
    ring
  linarith

theorem tailOK_geom (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) (hx : tx K < m) (hβ : tb m K < 2) :
    ∀ (d k U : ℕ), K ≤ k → U ≤ 2 ^ (k + d) →
      TailOK k U ((1 / 3) * (tb m K - 1) / (1 - tb m K / 2) / 2 ^ k)
  | 0, k, U, _, hU =>
      tailOK_of_le k U _ hU
        (div_nonneg (div_nonneg (mul_nonneg (by norm_num)
          (by have := one_le_tb m K hm hx; linarith)) (by linarith)) (by positivity))
  | d + 1, k, U, hk, hU => by
      have hxk : tx k < m := lt_of_le_of_lt (tx_anti K k hK hk) hx
      have ih := tailOK_geom m K hm hK hx hβ d (k + 1) U (by omega)
        (by rw [add_right_comm, add_assoc]; exact hU)
      intro L hs hL
      exact (tailOK_step m k U _ hm (by omega) hxk ih L hs hL).trans
        (geom_step k (tb m k) (tb m K) (one_le_tb m k hm hxk) (tb_anti m K k hm hK hk hx) hβ)

theorem tailOK_tT (m : ℕ) (hm : 1 ≤ m) : ∀ (J k U : ℕ), 1 ≤ k → tx k < m → tb m (k + J) < 2 →
    TailOK k U (tT m J k)
  | 0, k, U, hk, hx, hβ =>
      tailOK_geom m k hm hk hx hβ U k U le_rfl
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left U k)))
  | J + 1, k, U, hk, hx, hβ =>
      tailOK_step m k U _ hm hk hx
        (tailOK_tT m hm J (k + 1) U (by omega)
          (lt_of_le_of_lt (tx_anti k (k + 1) hk (Nat.le_succ k)) hx)
          (by rw [add_right_comm, add_assoc]; exact hβ))

theorem exists_bound : ∀ L : List ℕ, ∃ U, ∀ q ∈ L, q ≤ U
  | [] => ⟨0, by simp⟩
  | q :: L => by
      obtain ⟨U, hU⟩ := exists_bound L
      refine ⟨max q U, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (hU x hx).trans (le_max_right _ _)

theorem tail_bound_gen (m k0 J : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k0) (hx : tx k0 < m)
    (hβ : tb m (k0 + J) < 2) (L : List ℕ) (hs : L.Pairwise (· < ·))
    (hL : ∀ q ∈ L, q.Prime ∧ 2 ^ k0 < q) : costAux L 1 ≤ tT m J k0 := by
  obtain ⟨U, hU⟩ := exists_bound L
  exact tailOK_tT m hm J k0 U hk hx hβ L hs (fun q hq => ⟨(hL q hq).1, (hL q hq).2, hU q hq⟩)

theorem tT_14 : tT 8 8 14 ≤ 1 / 10000 := by
  norm_num [tT, tr, tb, tx]

end Tail

theorem tail_bound (L : List ℕ) (hs : L.Pairwise (· < ·))
    (hp : ∀ q ∈ L, q.Prime ∧ 16384 < q) : costAux L 1 ≤ 1 / 10000 :=
  (Tail.tail_bound_gen 8 14 8 (by norm_num) (by norm_num) (by norm_num [Tail.tx])
    (by norm_num [Tail.tb, Tail.tx]) L hs
    (fun q hq => ⟨(hp q hq).1, by simpa using (hp q hq).2⟩)).trans Tail.tT_14

namespace Head

def isP (ps : List ℕ) (q : ℕ) : Bool := ps.all fun p => Nat.ble 1 (q % p) || Nat.beq q p

theorem isP_of_prime {ps : List ℕ} (hps : ∀ p ∈ ps, p ≠ 1) {q : ℕ} (hq : q.Prime) :
    isP ps q = true := by
  unfold isP
  rw [List.all_eq_true]
  intro p hp
  rw [Bool.or_eq_true]
  rcases Nat.eq_zero_or_pos (q % p) with h0 | hpos
  · right
    rcases (Nat.dvd_prime hq).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
    · exact absurd h1 (hps p hp)
    · rw [h1]
      exact Nat.beq_refl q
  · left
    exact Nat.ble_eq_true_of_le hpos

def stepC (m C : ℕ) : ℕ := C * (3 * (m * m) + 4 * (3 * m + 2)) / (3 * (m * m)) + 1

def stepS (m C S : ℕ) : ℕ := S + 4 * C / (3 * (m * m)) + 1

def headOK (ps : List ℕ) (Sb Cb : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, C, S => Nat.ble S Sb && Nat.ble C Cb
  | n + 1, q, C, S =>
    bif isP ps q then
      Nat.ble (stepS (q - 1) C S) Sb &&
        headOK ps Sb Cb n (q + 1) (stepC (q - 1) C) (stepS (q - 1) C S)
    else headOK ps Sb Cb n (q + 1) C S

theorem div_le_succ (a b : ℕ) (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ ((a / b + 1 : ℕ) : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h : a ≤ (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  exact_mod_cast h

theorem gfac_succ {m : ℕ} (hm : 0 < m) :
    gfac (m + 1) = ((3 * (m * m) + 4 * (3 * m + 2) : ℕ) : ℚ) / ((3 * (m * m) : ℕ) : ℚ) := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
  unfold gfac
  rw [h1]
  push_cast
  field_simp
  ring

theorem le_stepC (m C : ℕ) (hm : 0 < m) : C ≤ stepC m C := by
  have hd : 0 < 3 * (m * m) := Nat.mul_pos (by norm_num) (Nat.mul_pos hm hm)
  have h : C ≤ C * (3 * (m * m) + 4 * (3 * m + 2)) / (3 * (m * m)) := by
    rw [Nat.le_div_iff_mul_le hd]
    exact Nat.mul_le_mul_left C (Nat.le_add_right _ _)
  exact Nat.le_succ_of_le h

theorem le_stepS (m C S : ℕ) : S ≤ stepS m C S :=
  Nat.le_succ_of_le (Nat.le_add_right _ _)

theorem stepC_bound {m C : ℕ} (hm : 0 < m) {x : ℚ} (hx : x ≤ (C : ℚ)) :
    x * gfac (m + 1) ≤ ((stepC m C : ℕ) : ℚ) := by
  have hd : 0 < 3 * (m * m) := Nat.mul_pos (by norm_num) (Nat.mul_pos hm hm)
  rw [gfac_succ hm]
  refine le_trans (mul_le_mul_of_nonneg_right hx
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  rw [← mul_div_assoc, ← Nat.cast_mul]
  exact div_le_succ _ _ hd

theorem stepS_bound {m C S : ℕ} (hm : 0 < m) {x y : ℚ} (hx : x ≤ (C : ℚ)) (hy : y ≤ (S : ℚ)) :
    y + 4 * x / (3 * (((m + 1 : ℕ) : ℚ) - 1) ^ 2) ≤ ((stepS m C S : ℕ) : ℚ) := by
  have hd : 0 < 3 * (m * m) := Nat.mul_pos (by norm_num) (Nat.mul_pos hm hm)
  have hm' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have h1 : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
  have h3 : 4 * (C : ℚ) / (3 * (m : ℚ) ^ 2) = ((4 * C : ℕ) : ℚ) / ((3 * (m * m) : ℕ) : ℚ) := by
    push_cast
    ring
  have h2 : 4 * x / (3 * (m : ℚ) ^ 2) ≤ ((4 * C : ℕ) : ℚ) / ((3 * (m * m) : ℕ) : ℚ) := by
    rw [← h3]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h4 := div_le_succ (4 * C) (3 * (m * m)) hd
  have h5 : ((stepS m C S : ℕ) : ℚ) = (S : ℚ) + ((4 * C / (3 * (m * m)) + 1 : ℕ) : ℚ) := by
    unfold stepS
    push_cast
    ring
  rw [h1, h5]
  linarith

theorem headOK_sound {ps : List ℕ} (hps : ∀ p ∈ ps, p ≠ 1) {Sb Cb D : ℕ} :
    ∀ (n q C S : ℕ) (c s : ℚ) (L : List ℕ), 2 ≤ q → 0 ≤ c → c * (D : ℚ) ≤ (C : ℚ) →
      s * (D : ℚ) ≤ (S : ℚ) → headOK ps Sb Cb n q C S = true → L.Pairwise (· < ·) →
      (∀ a ∈ L, a.Prime ∧ q ≤ a ∧ a < q + n) →
      (s + costAux L c) * (D : ℚ) ≤ (Sb : ℚ) ∧ c * (L.map gfac).prod * (D : ℚ) ≤ (Cb : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro q C S c s L _ _ hC hS hok _ hmem
    have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons a L' =>
        have h := (hmem a (by simp)).2
        omega
    subst hL
    rw [headOK, Bool.and_eq_true] at hok
    refine ⟨?_, ?_⟩
    · have h : (S : ℚ) ≤ (Sb : ℚ) := by exact_mod_cast Nat.le_of_ble_eq_true hok.1
      simp only [costAux, add_zero]
      exact le_trans hS h
    · have h : (C : ℚ) ≤ (Cb : ℚ) := by exact_mod_cast Nat.le_of_ble_eq_true hok.2
      simp only [List.map_nil, List.prod_nil, mul_one]
      exact le_trans hC h
  | succ n ih =>
    intro q C S c s L hq hc hC hS hok hpw hmem
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have hm : 0 < m := by omega
    rw [headOK] at hok
    simp only [Nat.add_sub_cancel] at hok
    have hskip : (∀ b ∈ L, m + 1 + 1 ≤ b) →
        (s + costAux L c) * (D : ℚ) ≤ (Sb : ℚ) ∧ c * (L.map gfac).prod * (D : ℚ) ≤ (Cb : ℚ) := by
      intro hb
      have hmem' : ∀ a ∈ L, a.Prime ∧ m + 1 + 1 ≤ a ∧ a < m + 1 + 1 + n := by
        intro a ha
        have h := hmem a ha
        exact ⟨h.1, hb a ha, by omega⟩
      cases hP : isP ps (m + 1) with
      | false =>
        rw [hP, cond_false] at hok
        exact ih (m + 1 + 1) C S c s L (by omega) hc hC hS hok hpw hmem'
      | true =>
        rw [hP, cond_true, Bool.and_eq_true] at hok
        have hC' : c * (D : ℚ) ≤ ((stepC m C : ℕ) : ℚ) :=
          le_trans hC (by exact_mod_cast le_stepC m C hm)
        have hS' : s * (D : ℚ) ≤ ((stepS m C S : ℕ) : ℚ) :=
          le_trans hS (by exact_mod_cast le_stepS m C S)
        exact ih (m + 1 + 1) _ _ c s L (by omega) hc hC' hS' hok.2 hpw hmem'
    cases L with
    | nil => exact hskip (by simp)
    | cons a L' =>
      have ha := hmem a (by simp)
      rw [List.pairwise_cons] at hpw
      by_cases hav : a = m + 1
      · subst hav
        have hP : isP ps (m + 1) = true := isP_of_prime hps ha.1
        rw [hP, cond_true, Bool.and_eq_true] at hok
        have hg : 0 ≤ gfac (m + 1) := by
          rw [gfac_succ hm]
          exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hC' : c * gfac (m + 1) * (D : ℚ) ≤ ((stepC m C : ℕ) : ℚ) := by
          have h := stepC_bound hm hC
          have e : c * gfac (m + 1) * (D : ℚ) = c * (D : ℚ) * gfac (m + 1) := by ring
          rw [e]
          exact h
        have hS' : (s + 4 * c / (3 * (((m + 1 : ℕ) : ℚ) - 1) ^ 2)) * (D : ℚ)
            ≤ ((stepS m C S : ℕ) : ℚ) := by
          have h := stepS_bound hm hC hS
          have e : (s + 4 * c / (3 * (((m + 1 : ℕ) : ℚ) - 1) ^ 2)) * (D : ℚ)
              = s * (D : ℚ) + 4 * (c * (D : ℚ)) / (3 * (((m + 1 : ℕ) : ℚ) - 1) ^ 2) := by ring
          rw [e]
          exact h
        have hmem' : ∀ b ∈ L', b.Prime ∧ m + 1 + 1 ≤ b ∧ b < m + 1 + 1 + n := by
          intro b hb
          have h1 := hmem b (List.mem_cons_of_mem _ hb)
          have h2 := hpw.1 b hb
          exact ⟨h1.1, by omega, by omega⟩
        have h := ih (m + 1 + 1) _ _ _ _ L' (by omega) (mul_nonneg hc hg) hC' hS' hok.2 hpw.2 hmem'
        refine ⟨?_, ?_⟩
        · have e : (s + costAux ((m + 1) :: L') c) * (D : ℚ)
              = (s + 4 * c / (3 * (((m + 1 : ℕ) : ℚ) - 1) ^ 2) + costAux L' (c * gfac (m + 1)))
                * (D : ℚ) := by
            simp only [costAux]
            ring
          rw [e]
          exact h.1
        · have e : c * (List.map gfac ((m + 1) :: L')).prod * (D : ℚ)
              = c * gfac (m + 1) * (List.map gfac L').prod * (D : ℚ) := by
            simp only [List.map_cons, List.prod_cons]
            ring
          rw [e]
          exact h.2
      · apply hskip
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · omega
        · have := hpw.1 b hb
          omega

theorem head_bound_of {ps : List ℕ} (hps : ∀ p ∈ ps, p ≠ 1) {Sb Cb D n Xb : ℕ} (hD : 0 < D)
    (hX : Xb ≤ n + 4) (hrun : headOK ps Sb Cb n 5 D 0 = true) (L : List ℕ)
    (hL : L.Pairwise (· < ·)) (hmem : ∀ q ∈ L, q.Prime ∧ 5 ≤ q ∧ q ≤ Xb) :
    costAux L 1 ≤ (Sb : ℚ) / (D : ℚ) ∧ (L.map gfac).prod ≤ (Cb : ℚ) / (D : ℚ) := by
  have hD' : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hmem' : ∀ a ∈ L, a.Prime ∧ 5 ≤ a ∧ a < 5 + n := by
    intro a ha
    have h := hmem a ha
    exact ⟨h.1, h.2.1, by omega⟩
  have h := headOK_sound hps (Sb := Sb) (Cb := Cb) (D := D) n 5 D 0 1 0 L (by norm_num)
    (by norm_num) (by simp) (by simp) hrun hL hmem'
  rw [le_div_iff₀ hD', le_div_iff₀ hD']
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    rw [zero_add] at h1
    exact h1
  · have h2 := h.2
    rw [one_mul] at h2
    exact h2

def trialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127]

theorem head_run :
    headOK trialPrimes 81300000000000000000 83600000000000000000000 16380 5
      100000000000000000000 0 = true := by
  decide +kernel

end Head

theorem head_bound (L : List ℕ) (hs : L.Pairwise (· < ·))
    (hp : ∀ q ∈ L, q.Prime ∧ 5 ≤ q ∧ q ≤ 16384) :
    costAux L 1 ≤ 813 / 1000 ∧ (L.map gfac).prod ≤ 836 := by
  have h := Head.head_bound_of (ps := Head.trialPrimes) (by decide) (by norm_num)
    (by norm_num : 16384 ≤ 16380 + 4) Head.head_run L hs hp
  exact ⟨le_trans h.1 (by norm_num), le_trans h.2 (by norm_num)⟩

theorem costAux_nil (C : ℚ) : costAux [] C = 0 := rfl

theorem costAux_cons (q : ℕ) (rest : List ℕ) (C : ℚ) :
    costAux (q :: rest) C = 4 * C / (3 * ((q : ℚ) - 1) ^ 2) + costAux rest (C * gfac q) := rfl

theorem costAux_scale : ∀ (L : List ℕ) (C : ℚ), costAux L C = C * costAux L 1
  | [], C => by rw [costAux_nil, costAux_nil, mul_zero]
  | q :: rest, C => by
    rw [costAux_cons, costAux_cons, costAux_scale rest (C * gfac q),
      costAux_scale rest (1 * gfac q)]
    ring

theorem costAux_append : ∀ (L₁ L₂ : List ℕ) (C : ℚ),
    costAux (L₁ ++ L₂) C = costAux L₁ C + costAux L₂ (C * (L₁.map gfac).prod)
  | [], L₂, C => by
    rw [List.nil_append, costAux_nil, zero_add, List.map_nil, List.prod_nil, mul_one]
  | q :: L₁, L₂, C => by
    rw [List.cons_append, costAux_cons, costAux_cons, costAux_append L₁ L₂ (C * gfac q),
      List.map_cons, List.prod_cons, mul_assoc C (gfac q) (L₁.map gfac).prod, add_assoc]

theorem one_le_gfac (q : ℕ) (hq : 2 ≤ q) : 1 ≤ gfac q := by
  have h1 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h2 : (0 : ℚ) ≤ 4 * (3 * (q : ℚ) - 1) / (3 * ((q : ℚ) - 1) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  unfold gfac
  linarith

theorem costAux_nonneg (L : List ℕ) (hL : ∀ q ∈ L, 2 ≤ q) (C : ℚ) (hC : 0 ≤ C) :
    0 ≤ costAux L C := by
  induction L generalizing C with
  | nil => rw [costAux_nil]
  | cons q rest ih =>
    rw [costAux_cons]
    have hg : 1 ≤ gfac q := one_le_gfac q (hL q List.mem_cons_self)
    have h1 : 0 ≤ 4 * C / (3 * ((q : ℚ) - 1) ^ 2) := div_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ costAux rest (C * gfac q) :=
      ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) (C * gfac q)
        (mul_nonneg hC (by linarith))
    linarith

theorem costAux_le_costAux {L₁ L₂ : List ℕ} (h : L₁.Sublist L₂) :
    (∀ q ∈ L₂, 2 ≤ q) → ∀ C₁ C₂ : ℚ, 0 ≤ C₁ → C₁ ≤ C₂ → costAux L₁ C₁ ≤ costAux L₂ C₂ := by
  induction h with
  | slnil =>
    intro _ C₁ C₂ _ _
    rw [costAux_nil, costAux_nil]
  | @cons l₁ l₂ q _ ih =>
    intro hL C₁ C₂ h0 hle
    rw [costAux_cons]
    have hg : 1 ≤ gfac q := one_le_gfac q (hL q List.mem_cons_self)
    have hC2 : 0 ≤ C₂ := le_trans h0 hle
    have h1 : 0 ≤ 4 * C₂ / (3 * ((q : ℚ) - 1) ^ 2) := div_nonneg (by linarith) (by positivity)
    have h2 := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) C₁ (C₂ * gfac q) h0
      (le_trans hle (le_mul_of_one_le_right hC2 hg))
    linarith
  | @cons_cons l₁ l₂ q _ ih =>
    intro hL C₁ C₂ h0 hle
    rw [costAux_cons, costAux_cons]
    have hg : 1 ≤ gfac q := one_le_gfac q (hL q List.mem_cons_self)
    have h1 : 4 * C₁ / (3 * ((q : ℚ) - 1) ^ 2) ≤ 4 * C₂ / (3 * ((q : ℚ) - 1) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) (C₁ * gfac q) (C₂ * gfac q)
      (mul_nonneg h0 (by linarith)) (mul_le_mul_of_nonneg_right hle (by linarith))
    linarith

theorem costAux_le_of_sublist {L₁ L₂ : List ℕ} (h : L₁.Sublist L₂) (hL : ∀ q ∈ L₂, 2 ≤ q)
    (C : ℚ) (hC : 0 ≤ C) : costAux L₁ C ≤ costAux L₂ C :=
  costAux_le_costAux h hL C C hC (le_refl C)

theorem one_le_prod_gfac (L : List ℕ) (hL : ∀ q ∈ L, 2 ≤ q) : 1 ≤ (L.map gfac).prod := by
  induction L with
  | nil => rw [List.map_nil, List.prod_nil]
  | cons q rest ih =>
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_gfac q (hL q List.mem_cons_self))
      (ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)))

theorem prod_gfac_le_of_sublist {L₁ L₂ : List ℕ} (h : L₁.Sublist L₂) (hL : ∀ q ∈ L₂, 2 ≤ q) :
    (L₁.map gfac).prod ≤ (L₂.map gfac).prod := by
  revert hL
  induction h with
  | slnil =>
    intro _
    exact le_refl _
  | @cons l₁ l₂ q _ ih =>
    intro hL
    rw [List.map_cons, List.prod_cons]
    have hL' : ∀ r ∈ l₂, 2 ≤ r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    exact le_trans (ih hL') (le_mul_of_one_le_left
      (le_trans zero_le_one (one_le_prod_gfac l₂ hL')) (one_le_gfac q (hL q List.mem_cons_self)))
  | @cons_cons l₁ l₂ q _ ih =>
    intro hL
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hg : 1 ≤ gfac q := one_le_gfac q (hL q List.mem_cons_self)
    exact mul_le_mul_of_nonneg_left (ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)))
      (by linarith)

theorem sublist_of_pairwise_lt_of_subset {L₁ L₂ : List ℕ} (h₁ : L₁.Pairwise (· < ·))
    (h₂ : L₂.Pairwise (· < ·)) (hsub : ∀ q ∈ L₁, q ∈ L₂) : L₁.Sublist L₂ := by
  induction L₂ generalizing L₁ with
  | nil =>
    cases L₁ with
    | nil => exact List.Sublist.slnil
    | cons a l₁ => exact absurd (hsub a List.mem_cons_self) List.not_mem_nil
  | cons b l₂ ih =>
    have h₂' := List.pairwise_cons.mp h₂
    cases L₁ with
    | nil => exact List.nil_sublist _
    | cons a l₁ =>
      have h₁' := List.pairwise_cons.mp h₁
      by_cases hab : a = b
      · rw [hab]
        refine List.Sublist.cons_cons b (ih h₁'.2 h₂'.2 ?_)
        intro q hq
        have hlt : a < q := h₁'.1 q hq
        rcases List.mem_cons.mp (hsub q (List.mem_cons_of_mem _ hq)) with h | h
        · exfalso
          omega
        · exact h
      · have ha : a ∈ l₂ := by
          rcases List.mem_cons.mp (hsub a List.mem_cons_self) with h | h
          · exact absurd h hab
          · exact h
        have hba : b < a := h₂'.1 a ha
        refine List.Sublist.cons b (ih h₁ h₂'.2 ?_)
        intro q hq
        have hge : a ≤ q := by
          rcases List.mem_cons.mp hq with h | h
          · omega
          · exact le_of_lt (h₁'.1 q h)
        rcases List.mem_cons.mp (hsub q hq) with h | h
        · exfalso
          omega
        · exact h

theorem fold_le_costAux : ∀ (ps : List ℕ) (a C e : ℚ),
    (ps.foldl
      (fun (s : ℚ × ℚ × ℚ) (p : ℕ) =>
        (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
         s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
         s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2))))
      (a, C, e)).2.2 ≤ e + costAux ps C
  | [], a, C, e => by
    show e ≤ e + costAux [] C
    rw [costAux_nil, add_zero]
  | p :: ps, a, C, e => by
    rw [List.foldl_cons, costAux_cons]
    have ih := fold_le_costAux ps (a * (1 + 4 / (3 * ((p : ℚ) - 1)))) (C * gfac p)
      (e + min (a / ((p : ℚ) - 1)) (4 * C / (3 * ((p : ℚ) - 1) ^ 2)))
    have hmin : min (a / ((p : ℚ) - 1)) (4 * C / (3 * ((p : ℚ) - 1) ^ 2))
        ≤ 4 * C / (3 * ((p : ℚ) - 1) ^ 2) := min_le_right _ _
    exact le_trans ih (by linarith)

theorem fold_lt_one_of_costAux
    (h : ∀ L : List ℕ, L.Pairwise (· < ·) → (∀ q ∈ L, q.Prime ∧ 5 ≤ q) → costAux L 1 < 1) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime ∧ 5 ≤ p) →
    (ps.foldl
      (fun (s : ℚ × ℚ × ℚ) (p : ℕ) =>
        (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
         s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
         s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2))))
      (1, 1, 0)).2.2 < 1 := by
  intro ps hpw hp
  have h1 := fold_le_costAux ps 1 1 0
  rw [zero_add] at h1
  exact lt_of_le_of_lt h1 (h ps hpw hp)

theorem filter_le_append_filter_lt (X : ℕ) (L : List ℕ) (hs : L.Pairwise (· < ·)) :
    L.filter (· ≤ X) ++ L.filter (X < ·) = L := by
  induction L with
  | nil => rfl
  | cons q rest ih =>
    have hrest := ih (List.Pairwise.of_cons hs)
    have hq : ∀ r ∈ rest, q < r := (List.pairwise_cons.mp hs).1
    by_cases h : q ≤ X
    · have h' : ¬ X < q := not_lt.mpr h
      rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h'),
        List.cons_append, hrest]
    · have h' : X < q := not_le.mp h
      have hnil : rest.filter (· ≤ X) = [] :=
        List.filter_eq_nil_iff.mpr fun r hr => by
          have := hq r hr
          simp only [decide_eq_true_eq]
          omega
      have hself : rest.filter (X < ·) = rest :=
        List.filter_eq_self.mpr fun r hr => by
          have := hq r hr
          simp only [decide_eq_true_eq]
          omega
      rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h'),
        hnil, List.nil_append, hself]

theorem costAux_lt_one_of
    (hhead : ∀ L : List ℕ, L.Pairwise (· < ·) → (∀ q ∈ L, q.Prime ∧ 5 ≤ q ∧ q ≤ 16384) →
      costAux L 1 ≤ 813 / 1000 ∧ (L.map gfac).prod ≤ 836)
    (htail : ∀ L : List ℕ, L.Pairwise (· < ·) → (∀ q ∈ L, q.Prime ∧ 16384 < q) →
      costAux L 1 ≤ 1 / 10000)
    (L : List ℕ) (hs : L.Pairwise (· < ·)) (hp : ∀ q ∈ L, q.Prime ∧ 5 ≤ q) :
    costAux L 1 < 1 := by
  have hsplit := filter_le_append_filter_lt 16384 L hs
  obtain ⟨hH, hG⟩ := hhead (L.filter (· ≤ 16384)) (hs.filter _) (fun q hq => by
    have h := List.mem_filter.mp hq
    exact ⟨(hp q h.1).1, (hp q h.1).2, by simpa using h.2⟩)
  have hT := htail (L.filter (16384 < ·)) (hs.filter _) (fun q hq => by
    have h := List.mem_filter.mp hq
    exact ⟨(hp q h.1).1, by simpa using h.2⟩)
  have h0 : 0 ≤ costAux (L.filter (16384 < ·)) 1 :=
    costAux_nonneg _ (fun q hq => by
      have h := (hp q (List.mem_filter.mp hq).1).2
      omega) 1 zero_le_one
  have e : costAux L 1 = costAux (L.filter (· ≤ 16384) ++ L.filter (16384 < ·)) 1 := by
    rw [hsplit]
  rw [e, costAux_append, costAux_scale (L.filter (16384 < ·)), one_mul]
  have h1 : ((L.filter (· ≤ 16384)).map gfac).prod * costAux (L.filter (16384 < ·)) 1
      ≤ 836 * (1 / 10000) := mul_le_mul hG hT h0 (by norm_num)
  linarith

theorem costAux_lt_one (L : List ℕ) (hs : L.Pairwise (· < ·))
    (hp : ∀ q ∈ L, q.Prime ∧ 5 ≤ q) : costAux L 1 < 1 :=
  costAux_lt_one_of head_bound tail_bound L hs hp

end HN

end Erdos7MB

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R1.H2 :=
  Erdos7MB.HN.fold_lt_one_of_costAux Erdos7MB.HN.costAux_lt_one
