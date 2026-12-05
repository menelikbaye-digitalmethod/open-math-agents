import OMAReductions.R_oeis_a047949_R1

namespace OMA.Auto

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pr_iff x)

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((2 ≤ n) ∧ (n ≤ 1001))) || decide (((e % 94 : ℕ)) ≤ n ∧ Nat.Prime (n - ((e % 94 : ℕ))) ∧ Nat.Prime (n + ((e % 94 : ℕ))))

set_option maxRecDepth 100000 in
theorem hgo : goW P 94 900 126501463630236540682365421456337646095417479312722216499925790961369921361014694552855907470934457879203049232773792379028606675676936273453253106827887527563379865363360966643505171146007945052709169834250848783215157466217412990183001171238862965798892717243315794642020261163579271068982213374985154885512550840715451518500336339795353052344360070949025938944588887703724429221452603954690796002868804415606731793817377167534485497370704635623563054256792400128649514776449554652920469466603049582584224448849267648332011527737292065742724205854634350418155688989182425433513374937974710322206910035515814014844621039008676676194563284446302359897488481925354232868903674589652668913371769793595903771199941274988368291389458209621877296872578732857963216761044249046548350338099313748428962636610431501585637675603733447953178873753391126571736509462614324203253868980984026696947002907494134223625417963687135175154488293884414585630042315337162580020692345776547926873057580109363095482066181969915568349642787094691107218223781338484337698023694320109537737343978861852715883242686754373159755196347550946469328607975892102401843814706177462511776691761296598044200204432188312898641132754769931607632157941937922496038120781753145900522145587110157136019311162427346103789048196714862501437293502344659073712547082896659350733453336114586832740548527629339175575864979864443495994622105024024148771342681252420004465003098866567052945926099787118001759724788145515151210740348221786064175482608126801362691732064800988082597394850009415036426784459934010597526519734900364210224060544936170392236678706419026713628793205923533419563579653968207768045513899141591562231639226161472463050035300871932732649310640410657228625980321111544467922321825778723953383662806356 2 = true ∧ goW P 94 100 39563449541676352313263348244414307801563915912229241384348093039315509717181988913232635695217558728760510222756366480761996812471772174776652757668097845119316431923666172083008591934866838008811 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a047949_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 902
    · have := goWS _ _ _ _ _ hgo.1 (n - 2) (by omega)
      rwa [show 2 + (n - 2) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 902) (by omega)
      rwa [show 902 + (n - 902) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, he⟩
