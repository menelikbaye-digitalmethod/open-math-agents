import OMAReductions.R_OeisA232194_conjecture_4_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((n > 1) ∧ (n ≤ 1000) ∧ (n ≠ 8))) || decide (0 < ((e % 72 : ℕ)) ∧ 0 < (n - ((e % 72 : ℕ))) ∧ ((e % 72 : ℕ)) + (n - ((e % 72 : ℕ))) = n ∧ (n * ((e % 72 : ℕ)) ^ 2 + (n - ((e % 72 : ℕ)))).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 72 900 63652036269950451106223384045213592549498135691469555109674444650935904070347754210869221969740068450011946441642103968385383964193727713474631541001826522024822571069672890720498796012764198556734385942286668289143485594581694285024930701325845497274144972062346565034011152026563768930304889357695069404943641908939770193179748682465344950658108625377785758456374109776545904001705549102949583295211956233653590613924537507819884334881968764233021622614957698787245234592019384573254373202622914728535956773182554858402060849593227130070615417987491576716166100383939693951703852008923840587089738463796107907495194092360980225738232026024682538125544189657772435659799175921994667698010600503311459815063937355664480972998844896198763836621269647885686262169824648334536861275087989828218335619255303073465233522246835285278105856875549075670839558661156921264925378085633795125185866444997358857651901156274544242598959368833995201174088671751262918205962960114260643543903664822987115831543445964261251675094086222722964299291513871719377973145237586353773705365002600736480714110737644080647882807323834397050801569536942505707921550292528636914370122903846199981351774654331047571769157755386263011998050771945515126061795761875929295634136102564296223877571324712137948251104862543529524639967813961077721005752623229881757419318586745898981091235598803601806833250244820845212467057692453193539721939711534949671874046624674642611193795647996494097179412166120025462311939450246244746765410385737957566719217209504969444704775040243749876870550933711240429562053090703570489505601532744581230521084436718323158398270006953567302890670619295197323598197564246153 2 = true ∧ goW P 72 99 105922758243462307841741658534852645660338224918031788901804502057227692610635652492466362896777443853223299185478682640369874357849331367142520627865071898265056876303323586090433877 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA232194_conjecture_4_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 902
    · have := goWS _ _ _ _ _ hgo.1 (n - 2) (by omega)
      rwa [show 2 + (n - 2) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 902) (by omega)
      rwa [show 902 + (n - 902) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, he⟩
