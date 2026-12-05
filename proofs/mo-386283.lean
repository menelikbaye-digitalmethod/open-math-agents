import OMAStatements.S_mo_386283
import Mathlib

namespace OMA.P_mo_386283

open OMA.S_mo_386283

variable {G : Type} [Group G]

/-- p-th powers lie in every maximal subgroup of a finite p-group -/
lemma pow_mem_frattini [Finite G] {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) (g : G) :
    g ^ p ∈ frattini G := by
  have : Group.IsNilpotent G := hG.isNilpotent
  unfold frattini Order.radical
  rw [Subgroup.mem_iInf]
  intro M
  rw [Subgroup.mem_iInf]
  intro hM
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hQ : IsPGroup p (G ⧸ M) := hG.to_quotient M
  have hcard : Nat.card (G ⧸ M) = p := by
    rcases hQ.card_eq_or_dvd with h1 | hd
    · exfalso
      have : M = ⊤ := by
        rw [← Subgroup.index_eq_one]; exact h1
      exact hM.1 this
    · obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hd
      have hK : Subgroup.comap (QuotientGroup.mk' M) (Subgroup.zpowers y) = ⊤ := by
        by_contra hne
        have hle : M ≤ Subgroup.comap (QuotientGroup.mk' M) (Subgroup.zpowers y) := by
          intro m hm
          rw [Subgroup.mem_comap]
          have : (QuotientGroup.mk' M) m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
          rw [this]; exact one_mem _
        have heq : M = Subgroup.comap (QuotientGroup.mk' M) (Subgroup.zpowers y) := by
          by_contra hne2
          exact hne (hM.2 _ (lt_of_le_of_ne hle hne2))
        obtain ⟨y0, rfl⟩ := QuotientGroup.mk'_surjective M y
        have h3 : y0 ∈ M := by
          rw [heq, Subgroup.mem_comap]; exact Subgroup.mem_zpowers _
        have h4 : (QuotientGroup.mk' M) y0 = 1 := (QuotientGroup.eq_one_iff y0).mpr h3
        rw [h4, orderOf_one] at hy
        exact hp.out.one_lt.ne hy
      have htop : Subgroup.zpowers y = ⊤ := by
        rw [eq_top_iff]; intro q _
        obtain ⟨q0, rfl⟩ := QuotientGroup.mk'_surjective M q
        have h5 : q0 ∈ Subgroup.comap (QuotientGroup.mk' M) (Subgroup.zpowers y) := by
          rw [hK]; trivial
        exact h5
      rw [← hy, ← Nat.card_zpowers, htop, Subgroup.card_top]
  have h6 : ((g ^ p : G) : G ⧸ M) = 1 := by
    rw [QuotientGroup.mk_pow, ← hcard]; exact pow_card_eq_one'
  exact (QuotientGroup.eq_one_iff _).mp h6

lemma exists_aut [Finite G] (f : G → G) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hone : ∀ a, f a = 1 → a = 1) : ∃ α : MulAut G, ∀ g, α g = f g := by
  let φ : G →* G := MonoidHom.mk' f hmul
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr hone
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, Finite.surjective_of_injective hinj⟩, fun g => rfl⟩

lemma comm_mem (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ commutator G :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma pow_card_C {p : ℕ} (hcard : Nat.card (commutator G) = p) {z : G}
    (hz : z ∈ commutator G) : z ^ p = 1 := by
  have h := pow_card_eq_one' (G := commutator G) (x := ⟨z, hz⟩)
  rw [hcard] at h
  simpa using congrArg Subtype.val h

lemma mem_zpowers_C {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card (commutator G) = p) {c z : G}
    (hc : c ∈ commutator G) (hc1 : c ≠ 1) (hz : z ∈ commutator G) : ∃ k : ℤ, z = c ^ k := by
  have hc1' : (⟨c, hc⟩ : commutator G) ≠ 1 := by
    intro h; exact hc1 (by simpa using congrArg Subtype.val h)
  have h : (⟨z, hz⟩ : commutator G) ∈ Subgroup.zpowers (⟨c, hc⟩ : commutator G) :=
    mem_zpowers_of_prime_card hcard hc1'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
  refine ⟨k, ?_⟩
  have := congrArg Subtype.val hk
  simpa using this.symm

lemma nonabelian {p : ℕ} (hp : 1 < p) (hcard : Nat.card (commutator G) = p) :
    ∃ x y : G, x * y ≠ y * x := by
  by_contra h
  push_neg at h
  have hb : commutator G = ⊥ := by
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def, h a b]
    group
  rw [hb] at hcard
  simp at hcard
  omega

lemma zpow_per {x : G} {p : ℕ} (hx : x ^ p = 1) (n m : ℤ) : x ^ (n + p * m) = x ^ n := by
  rw [zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]

lemma mul_pow_two_step (g h z : G) (hz : ∀ x, z * x = x * z) (hgh : h * g = z * (g * h))
    (n : ℕ) : (g * h) ^ n = g ^ n * h ^ n * z ^ (n.choose 2) := by
  have hzc : ∀ (k : ℕ) (x : G), z ^ k * x = x * z ^ k := fun k x =>
    (Commute.pow_left (show Commute z x from hz x) k).eq
  have aux : ∀ k : ℕ, h ^ k * g = z ^ k * (g * h ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc h ^ (k + 1) * g = h ^ k * (h * g) := by rw [pow_succ, mul_assoc]
        _ = h ^ k * (z * (g * h)) := by rw [hgh]
        _ = z * (h ^ k * g) * h := by
            rw [← mul_assoc (h ^ k) z, ← hz (h ^ k)]; simp only [mul_assoc]
        _ = z * (z ^ k * (g * h ^ k)) * h := by rw [ih]
        _ = z ^ (k + 1) * (g * h ^ (k + 1)) := by
            rw [pow_succ' z, pow_succ h]; simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    calc (g * h) ^ (n + 1) = g ^ n * h ^ n * z ^ (n.choose 2) * (g * h) := by rw [pow_succ, ih]
      _ = g ^ n * (h ^ n * g) * h * z ^ (n.choose 2) := by
          rw [mul_assoc (g ^ n * h ^ n), hzc]; simp only [mul_assoc]
      _ = g ^ n * (z ^ n * (g * h ^ n)) * h * z ^ (n.choose 2) := by rw [aux]
      _ = g ^ (n + 1) * h ^ (n + 1) * (z ^ n * z ^ (n.choose 2)) := by
          rw [hzc n (g * h ^ n)]
          simp only [mul_assoc]
          rw [hzc n (h * z ^ (n.choose 2))]
          simp only [pow_succ, mul_assoc]
          rw [hzc n (z ^ (n.choose 2))]
      _ = g ^ (n + 1) * h ^ (n + 1) * z ^ ((n + 1).choose 2) := by rw [← pow_add, hc]

lemma mul_pow_p {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hCZ : ∀ z ∈ commutator G, ∀ x : G, z * x = x * z)
    (hcard : Nat.card (commutator G) = p) (g h : G) : (g * h) ^ p = g ^ p * h ^ p := by
  have hz : h * g * h⁻¹ * g⁻¹ ∈ commutator G := comm_mem h g
  have e := mul_pow_two_step g h _ (hCZ _ hz) (by group) p
  rw [e]
  have hd : p ∣ p.choose 2 :=
    hp.out.dvd_choose_self (by norm_num) (by have := hp.out.two_le; omega)
  obtain ⟨m, hm⟩ := hd
  rw [hm, pow_mul, pow_card_C hcard hz, one_pow, mul_one]

/-- the case p = 2 -/
lemma case_two [Finite G]
    (hCZ : ∀ z ∈ commutator G, ∀ x : G, z * x = x * z)
    (hcard : Nat.card (commutator G) = 2)
    (hpow : ∀ g : G, g ^ 2 ∈ commutator G)
    (hK : ∀ (α : MulAut G) (g : G), g⁻¹ * α g ∈ commutator G) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, y, hxy⟩ := nonabelian (by norm_num) hcard
  -- a noncentral element whose square is not 1
  have hw : ∃ w : G, (∃ g : G, g * w ≠ w * g) ∧ w ^ 2 ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    have hx : x ^ 2 = 1 := hcon x ⟨y, fun e => hxy e.symm⟩
    have hy : y ^ 2 = 1 := hcon y ⟨x, hxy⟩
    have hxy2 : (x * y) ^ 2 = 1 := by
      refine hcon (x * y) ⟨x, fun e => hxy ?_⟩
      have e2 : x * (x * y) = x * (y * x) := by rw [e, mul_assoc]
      exact mul_left_cancel e2
    apply hxy
    have e3 : y * x = x ^ 2 * (y * x) * y ^ 2 := by rw [hx, hy]; simp
    have e4 : x ^ 2 * (y * x) * y ^ 2 = x * (x * y) ^ 2 * y := by
      simp only [pow_two, mul_assoc]
    rw [e3, e4, hxy2]; simp
  obtain ⟨w, ⟨g0, hg0⟩, hw2⟩ := hw
  have hwC : w ^ 2 ∈ commutator G := hpow w
  have hw4 : (w ^ 2) ^ 2 = 1 := pow_card_C hcard hwC
  -- the key relation
  have key : ∀ h : G, h * w ≠ w * h → w * h * w = h := by
    intro h hh
    have hz : w * h * w⁻¹ * h⁻¹ ∈ commutator G := comm_mem w h
    have hz1 : w * h * w⁻¹ * h⁻¹ ≠ 1 := by
      intro e
      apply hh
      have : w * h = w * h * w⁻¹ * h⁻¹ * (h * w) := by group
      rw [e, one_mul] at this
      exact this.symm
    obtain ⟨k, hk⟩ := mem_zpowers_C hcard hwC hw2 hz
    have hk2 : w * h * w⁻¹ * h⁻¹ = w ^ 2 := by
      rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
      · exfalso
        apply hz1
        rw [hk, hm, zpow_mul, zpow_ofNat, hw4, one_zpow]
      · rw [hk, hm, zpow_add, zpow_mul, zpow_ofNat, hw4, one_zpow, one_mul, zpow_one]
    have e5 : h = w⁻¹ * (w * h * w⁻¹ * h⁻¹) * h * w := by group
    rw [hk2] at e5
    have e6 : w⁻¹ * w ^ 2 * h * w = w * h * w := by rw [pow_two]; group
    exact (e5.trans e6).symm
  classical
  obtain ⟨f, hf⟩ : ∃ f : G → G, ∀ g : G,
      (g * w = w * g → f g = g) ∧ (g * w ≠ w * g → f g = g * w) :=
    ⟨fun g => if g * w = w * g then g else g * w,
      fun g => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  have hmul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    by_cases ca : a * w = w * a <;> by_cases cb : b * w = w * b
    · have cab : a * b * w = w * (a * b) := by
        rw [mul_assoc, cb, ← mul_assoc, ca, mul_assoc]
      rw [(hf _).1 cab, (hf _).1 ca, (hf _).1 cb]
    · have cab : a * b * w ≠ w * (a * b) := by
        intro e
        apply cb
        have : a * (b * w) = a * (w * b) := by
          rw [← mul_assoc, e, ← mul_assoc, ← ca, mul_assoc]
        exact mul_left_cancel this
      rw [(hf _).2 cab, (hf _).1 ca, (hf _).2 cb, mul_assoc]
    · have cab : a * b * w ≠ w * (a * b) := by
        intro e
        apply ca
        have : a * w * b = w * a * b := by
          rw [mul_assoc, ← cb, ← mul_assoc, e, mul_assoc]
        exact mul_right_cancel this
      rw [(hf _).2 cab, (hf _).2 ca, (hf _).1 cb, mul_assoc, cb, mul_assoc]
    · have ka := key a ca
      have kb := key b cb
      have cab : a * b * w = w * (a * b) := by
        calc a * b * w = w * a * w * b * w := by rw [ka]
          _ = w * a * (w * b * w) := by simp only [mul_assoc]
          _ = w * (a * b) := by rw [kb, mul_assoc]
      rw [(hf _).1 cab, (hf _).2 ca, (hf _).2 cb]
      calc a * b = a * (w * b * w) := by rw [kb]
        _ = a * w * (b * w) := by simp only [mul_assoc]
  have hone : ∀ a, f a = 1 → a = 1 := by
    intro a ha
    by_cases ca : a * w = w * a
    · rw [(hf _).1 ca] at ha; exact ha
    · exfalso
      rw [(hf _).2 ca] at ha
      apply ca
      have e7 : a = w⁻¹ := eq_inv_of_mul_eq_one_left ha
      rw [e7]; simp
  obtain ⟨α, hα⟩ := exists_aut f hmul hone
  have h8 := hK α g0
  rw [hα, (hf _).2 hg0, inv_mul_cancel_left] at h8
  exact hg0 (hCZ w h8 g0).symm

/-- the case of an odd prime -/
lemma case_odd [Finite G] {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hCZ : ∀ z ∈ commutator G, ∀ x : G, z * x = x * z)
    (hcard : Nat.card (commutator G) = p)
    (hpow : ∀ g : G, g ^ p ∈ commutator G)
    (hK : ∀ (α : MulAut G) (g : G), g⁻¹ * α g ∈ commutator G) : False := by
  obtain ⟨x, y, hxy⟩ := nonabelian hp.out.one_lt hcard
  have hmp := mul_pow_p hodd hCZ hcard
  -- a noncentral element of order p
  have hw : ∃ w : G, (∃ g : G, g * w ≠ w * g) ∧ w ^ p = 1 := by
    by_cases hx : x ^ p = 1
    · exact ⟨x, ⟨y, fun e => hxy e.symm⟩, hx⟩
    · obtain ⟨k, hk⟩ := mem_zpowers_C hcard (hpow x) hx (hpow y)
      refine ⟨y * x ^ (-k), ⟨x, fun e => hxy ?_⟩, ?_⟩
      · have e1 : x ^ (-k) * x = x * x ^ (-k) := (Commute.zpow_self x (-k)).eq
        have e2 : x * y * x ^ (-k) = y * x * x ^ (-k) := by
          rw [mul_assoc, e, mul_assoc, e1, mul_assoc]
        exact mul_right_cancel e2
      · have e3 : (x ^ (-k)) ^ p = (x ^ p) ^ (-k) := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        rw [hmp, hk, e3, zpow_neg, mul_inv_cancel]
  obtain ⟨w, ⟨g0, hg0⟩, hwp⟩ := hw
  have hp2 : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hodd
    · exact h
  obtain ⟨c0, hc0⟩ : ∃ c0 : G, c0 = g0 * w * g0⁻¹ * w⁻¹ := ⟨_, rfl⟩
  have hc0C : c0 ∈ commutator G := by rw [hc0]; exact comm_mem g0 w
  have hc01 : c0 ≠ 1 := by
    intro e
    apply hg0
    have : g0 * w = g0 * w * g0⁻¹ * w⁻¹ * (w * g0) := by group
    rw [← hc0, e, one_mul] at this
    exact this
  have hc0p : c0 ^ p = 1 := pow_card_C hcard hc0C
  obtain ⟨d, hd⟩ : ∃ d : G, d = c0 ^ ((p + 1) / 2) := ⟨_, rfl⟩
  have hdC : d ∈ commutator G := by rw [hd]; exact pow_mem hc0C _
  have hdp : d ^ p = 1 := pow_card_C hcard hdC
  have hd2 : c0 = d ^ (2 : ℤ) := by
    have e : (p + 1) / 2 * 2 = p + 1 := by omega
    rw [hd, zpow_ofNat, ← pow_mul, e, pow_succ, hc0p, one_mul]
  have hD : ∀ (m : ℤ) (x : G), d ^ m * x = x * d ^ m := fun m x =>
    (Commute.zpow_left (show Commute d x from hCZ d hdC x) m).eq
  have hc0k : ∀ k : ℤ, c0 ^ k = d ^ (2 * k) := fun k => by rw [hd2, ← zpow_mul]
  -- the relation R g k : g * w = d ^ (2 * k) * (w * g)
  have exR : ∀ g : G, ∃ k : ℤ, g * w = d ^ (2 * k) * (w * g) := by
    intro g
    obtain ⟨k, hk⟩ := mem_zpowers_C hcard hc0C hc01 (comm_mem g w)
    refine ⟨k, ?_⟩
    rw [← hc0k, ← hk]
    group
  have hord : orderOf d = p := orderOf_eq_prime hdp (by
    intro e
    rw [e] at hd2
    exact hc01 (by rw [hd2]; simp))
  have Fwd : ∀ (g : G) (k k' : ℤ), g * w = d ^ (2 * k) * (w * g) →
      g * w = d ^ (2 * k') * (w * g) →
      w ^ k * d ^ (-(k * k)) = w ^ k' * d ^ (-(k' * k')) := by
    intro g k k' h1 h2
    have e1 : d ^ (2 * k) = d ^ (2 * k') := by
      rw [h1] at h2; exact mul_right_cancel h2
    have e2 : d ^ (2 * k - 2 * k') = 1 := by rw [zpow_sub, e1, mul_inv_cancel]
    have e3 : (p : ℤ) ∣ 2 * k - 2 * k' := by
      rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr e2
    have e4 : (p : ℤ) ∣ k - k' := by
      have h3 : (p : ℤ) ∣ 2 * (k - k') := by rw [mul_sub]; exact e3
      have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      rcases hpi.dvd_or_dvd h3 with h4 | h4
      · exfalso
        have h5 : p ∣ 2 := by exact_mod_cast h4
        have h6 := Nat.le_of_dvd (by norm_num) h5
        have h7 := hp.out.two_le
        omega
      · exact h4
    obtain ⟨m, hm⟩ := e4
    have e5 : k = k' + p * m := by rw [← hm]; ring
    have e6 : -(k * k) = -(k' * k') + p * (-(2 * k' * m + p * m * m)) := by rw [e5]; ring
    rw [e6, zpow_per hdp, e5, zpow_per hwp]
  choose kf hkf using exR
  obtain ⟨f, hf⟩ : ∃ f : G → G, ∀ (g : G) (k : ℤ), g * w = d ^ (2 * k) * (w * g) →
      f g = g * (w ^ k * d ^ (-(k * k))) :=
    ⟨fun g => g * (w ^ (kf g) * d ^ (-(kf g * kf g))),
      fun g k hk => by
        show g * (w ^ (kf g) * d ^ (-(kf g * kf g))) = g * (w ^ k * d ^ (-(k * k)))
        rw [Fwd g (kf g) k (hkf g) hk]⟩
  have hmul : ∀ a b, f (a * b) = f a * f b := by
    intro g h
    have ha := hkf g
    have hb := hkf h
    generalize kf g = a at ha
    generalize kf h = b at hb
    have hab : g * h * w = d ^ (2 * (a + b)) * (w * (g * h)) := by
      calc g * h * w = g * (h * w) := mul_assoc _ _ _
        _ = g * (d ^ (2 * b) * (w * h)) := by rw [hb]
        _ = d ^ (2 * b) * (g * w) * h := by
            rw [← mul_assoc g, ← hD (2 * b) g]; simp only [mul_assoc]
        _ = d ^ (2 * b) * (d ^ (2 * a) * (w * g)) * h := by rw [ha]
        _ = d ^ (2 * (a + b)) * (w * (g * h)) := by
            rw [mul_add, add_comm, zpow_add]; simp only [mul_assoc]
    rw [hf _ _ hab, hf _ _ ha, hf _ _ hb]
    -- w ^ a * h = h * (d ^ (2 * (-b) * a) * w ^ a)
    have hs : SemiconjBy h (d ^ (2 * (-b)) * w) w := by
      show h * (d ^ (2 * (-b)) * w) = w * h
      have e1 : d ^ (2 * (-b)) * d ^ (2 * b) = 1 := by
        rw [← zpow_add]; simp
      calc h * (d ^ (2 * (-b)) * w) = d ^ (2 * (-b)) * (h * w) := by
            rw [← mul_assoc, ← hD, mul_assoc]
        _ = d ^ (2 * (-b)) * (d ^ (2 * b) * (w * h)) := by rw [hb]
        _ = w * h := by rw [← mul_assoc, e1, one_mul]
    have hs2 := (hs.zpow_right a).eq
    obtain ⟨E, hE⟩ : ∃ E : ℤ, E = 2 * (-b) * a := ⟨_, rfl⟩
    have e2 : (d ^ (2 * (-b)) * w) ^ a = d ^ E * w ^ a := by
      rw [Commute.mul_zpow (show Commute (d ^ (2 * (-b))) w from hD _ w), ← zpow_mul, hE]
    rw [e2] at hs2
    have e3 : d ^ E * (d ^ (-(a * a)) * d ^ (-(b * b)))
        = d ^ (-((a + b) * (a + b))) := by
      rw [← zpow_add, ← zpow_add, hE]; congr 1; ring
    calc g * h * (w ^ (a + b) * d ^ (-((a + b) * (a + b))))
        = g * (h * (d ^ E * w ^ a)) * w ^ b
            * (d ^ (-(a * a)) * d ^ (-(b * b))) := by
          rw [← e3, zpow_add, hD E (w ^ a)]
          simp only [mul_assoc]
          rw [hD E (w ^ b * (d ^ (-(a * a)) * d ^ (-(b * b))))]
          simp only [mul_assoc]
          rw [hD E (d ^ (-(a * a)) * d ^ (-(b * b))), mul_assoc]
      _ = g * (w ^ a * h) * w ^ b * (d ^ (-(a * a)) * d ^ (-(b * b))) := by rw [hs2]
      _ = g * (w ^ a * d ^ (-(a * a))) * (h * (w ^ b * d ^ (-(b * b)))) := by
          simp only [mul_assoc]
          rw [hD (-(a * a)) (h * (w ^ b * d ^ (-(b * b))))]
          simp only [mul_assoc]
          rw [hD (-(a * a)) (d ^ (-(b * b)))]
  have hone : ∀ a, f a = 1 → a = 1 := by
    intro g hg
    have ha := hkf g
    generalize kf g = a at ha
    have hg' := hg
    rw [hf _ _ ha] at hg
    have e1 : g = (w ^ a * d ^ (-(a * a)))⁻¹ := eq_inv_of_mul_eq_one_left hg
    have c1 : Commute (w ^ a * d ^ (-(a * a))) w :=
      (Commute.zpow_self w a).mul_left (show Commute (d ^ (-(a * a))) w from hD _ w)
    have c2 : g * w = w * g := by rw [e1]; exact c1.inv_left.eq
    have h0 : g * w = d ^ (2 * (0 : ℤ)) * (w * g) := by simpa using c2
    have e2 := hf _ _ h0
    simp only [mul_zero, neg_zero, zpow_zero, mul_one] at e2
    rw [e2] at hg'
    exact hg'
  obtain ⟨α, hα⟩ := exists_aut f hmul hone
  have h1 : g0 * w = d ^ (2 * (1 : ℤ)) * (w * g0) := by
    rw [← hc0k, zpow_one, hc0]; group
  have h8 := hK α g0
  rw [hα, hf _ _ h1, inv_mul_cancel_left] at h8
  have h9 : w * d ^ (-1 : ℤ) ∈ commutator G := by simpa using h8
  have h10 : w ∈ commutator G := by
    have := mul_mem h9 hdC
    simpa using this
  exact hg0 (hCZ w h10 g0).symm

end OMA.P_mo_386283

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386283.main) := by
  rintro ⟨p, hp, G, inst, hfin, hG, -, hauto, h1, h2, h3⟩
  have : Fact p.Prime := ⟨hp⟩
  have hCZ : ∀ z ∈ commutator G, ∀ x : G, z * x = x * z := by
    intro z hz x
    rw [h1] at hz
    have h4 : (MulAut.conj x) z = z := hz (MulAut.conj x)
    rw [MulAut.conj_apply] at h4
    calc z * x = x * z * x⁻¹ * x := by rw [h4]
      _ = x * z := by group
  have hpow : ∀ g : G, g ^ p ∈ commutator G := fun g => by
    rw [h1, h2]; exact OMA.P_mo_386283.pow_mem_frattini hG g
  have hK : ∀ (α : MulAut G) (g : G), g⁻¹ * α g ∈ commutator G := by
    intro α g
    rw [h1]
    intro β
    have hm : g ∈ OMA.S_mo_386283.upperAutoCentralSet G 2 := by
      rw [hauto.2.1]; trivial
    have h5 := hm [α, β] rfl
    simp only [OMA.S_mo_386283.iterAutoComm, OMA.S_mo_386283.autoComm] at h5
    exact (inv_mul_eq_one.mp h5).symm
  by_cases h22 : p = 2
  · subst h22
    exact OMA.P_mo_386283.case_two hCZ h3 hpow hK
  · exact OMA.P_mo_386283.case_odd h22 hCZ h3 hpow hK
