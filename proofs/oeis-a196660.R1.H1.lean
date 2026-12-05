import OMAReductions.R_oeis_a196660_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((2 ≤ n) ∧ (n ≤ 1001))) || decide (0 < ((e % 42 : ℕ)) ∧ ((e % 42 : ℕ)) < n ∧ Nat.Prime (((e % 42 : ℕ)) * n + (n - 1)))

set_option maxRecDepth 100000 in
theorem hgo : goW P 42 900 21013613372710424281227637010228827739355436395902846981995062736204058695334686876136181771174841324410453046370117971273601368489702096740904612866775613634717202470604135741414179495060696095091589007025612852931054268425121300156770872785359076614656451371682809030539892192687049942456130524202262726807735927172503166581268721528691679007896985520399291837562853281298417481684164317793848417900467787188102992355645361686732472163661022760757444968403107583252855056401502759868481659072412147816878350116894956976472758912305281171035162809171867733719519162484075325593065561040447903044945550596336617141046903725236391653374834574387640806592351585318151637311898871091965836053019468603779989725972415759205059162646814344490716514014430617985658252879619861526583808178611619810380827836669163640080475452291197945646827364687552501280834641801082926430859698164772289193912467281043242228354996855665884280281752254885172186385133617435606325718059942586220499911047898816136896774932354018300886986785382209682658830174247379921264961195708760331231005804456184532120315426685387181330424339108391068977534920882722931331623347295870485915375161422003194224036625889847970931799076671726707166379098700561285070329684782558696559951988691116966922168872006570485503667129131758117938656212572662967108361527365384742763370964433345810922075901342934560417966621510371149448003519763949704188639204204918991338043883764439517936162873635786454263 2 = true ∧ goW P 42 100 152168702059955458047302710218653539607155056606790202343667980782146142936014629580189181096839476978307004060030447073451099565512525234745710077219267219561909 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a196660_R1.H1 := by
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
