import OMAReductions.R_oeis_a020483_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((n ≤ 999))) || decide (((e % 80 : ℕ)).Prime ∧ (((e % 80 : ℕ)) + 2 * n).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 80 900 23127824324085694917052680967774194541801919679520979911445207433860477508983730592490272531090490315231606918390986557822675571142792131532163157639425173284851090387339836924389177998373067673763592068443934979171622452363939044567891619860015181700638071454264922012587076992268023790682197466148482814135165547021631101855975724846479833873100412421407265104819880722316133414410178025375047167071411730809976953586359840960113743687473684994462326403460195995845067361361518675349148631318211636156426628290027873551383403782231196034636202711775680225218385845514882419792437333135203353670787393810846760709858507715213768292415085569431775305486410463822757212851371303875462497205458027882531892982133139656636980508153175579218022392561613158384753820748788839455506788117119893850960171853009808906402233125238698856821077852328751483218639955892754164672494195774631304918803396322763756286597666454407305852781351251614652809652731667315016694647169328451372740621790612334415993956144943752511488036955233126983061351413737974442466336647603948097415031707076041374751043291551670915270485696146876686957530868133764836819847818605517200058555832800603324827288211671794075084205515973649772549275500861084067717896276123193096041080915513365932544470248684771409652456371549744566971010601512887174549487816930815083190056858829963543388933818316192226314807428326505686392343557516388896443604686857283411701403004325563117810440555482367223188093141819981022906703214689894301257849136532447549542639106569409488514148076783653126857302801990176305489650527886549407930829179401644415642089424842256949163030210802466651257279407855701538624814092070070369400002595830788340879998175160035859442 0 = true ∧ goW P 80 100 1282817954586033787737631611986279947358207036644792373542219833899129940259314135336364087466714844342661071744001863021872850558793944796739994094663503852846301334998372603965253347887131 900 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a020483_R1.H1 := by
  intro n h0_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 900
    · have := goWS _ _ _ _ _ hgo.1 (n - 0) (by omega)
      rwa [show 0 + (n - 0) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 900) (by omega)
      rwa [show 900 + (n - 900) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd h0_ he
  · exact ⟨_, he⟩
