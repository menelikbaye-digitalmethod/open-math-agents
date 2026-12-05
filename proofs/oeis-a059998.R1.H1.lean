import OMAReductions.R_oeis_a059998_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((5 < n) ∧ (n ≤ 1005))) || decide (Nat.Prime ((e % 4 : ℕ)) ∧ Nat.Prime ((e / 4 % 74 : ℕ)) ∧ Nat.Prime (n - ((e % 4 : ℕ)) - ((e / 4 % 74 : ℕ))) ∧ ((e % 4 : ℕ)) + ((e / 4 % 74 : ℕ)) + (n - ((e % 4 : ℕ)) - ((e / 4 % 74 : ℕ))) = n)

set_option maxRecDepth 100000 in
theorem hgo : goW P 296 900 3893364030599260288300654796969189943121249748815585127772017308126669549906049930945831547372896297032552885361915234187533782641094916827166848781363312950782321596598580021590805139758578708599315464898968677349111777391823416231535652461189125145579427416298357078891642294605007259577442866956794564819011135211078009642059125740722967855838244782674983211387161163761621715223949666885474223634958758622881248855224654954669582445019153740340887646138722975057544014449766168121409126560376380033771857663064735562250059806736752678436816098762246617635950068238539138110761406856226514532154326510954960654548369612162307569438802538679406794548415430656959812572258647896701034748629691302140600920343591472503368846733910638072002092473590096140113537690284727417641788936316893321551219750263647478229599623652723648899145832351324836294537148346533762423141820727813785469320233160910946910153523246389855114474535951559072374250545225660205171459034592620460494703166739987214763020783385551587231433875319188045049477464173329764778681310051079824806174558815227143840505648522251764532700561667546130883165698194837777461851908463870724285984954160882720080243030155189902010748007091084795375489549899206692467484711808998002362626917492033945669167984741266192579017520111801820951301763907054374091350362396509952475038274499161174943172330286315384135753550522951583682186950180122454899399099837602431470423007156100766526925440020840565764149764856511822539424079640471637968210513396550300919800141247472220463847977895561541624043015729439997655711941869253182061556750846106924343823604895217454642031683281284022393186866837772282218942054417508426568868750084092965005890330882936943485640920559187398809743784377407398083042078295618554126345638069228685653940501380306146262140528694077931435306946674919400515964527899748870162161529652672356784275938081349307043919242479710242469491739213395214974247466405999200921153242565094597151198894952026684889600993869453306003175439614424798879476050266354810846301909039341824846243705895295749240672693292265838464930017213915723997380298459949231294030757065565934574321551664839066137818266519531881787241349196409494631614527329822768823432636186 6 = true ∧ goW P 296 100 1049570510407693525385422783344975536696184529978564862524055286205732628868945209295822750531579999826606430369133056966682034047697639539448926744357138806379103036582743853634230544873320997642171026299685584491272169391229539692242748115640286 906 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a059998_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 906
    · have := goWS _ _ _ _ _ hgo.1 (n - 6) (by omega)
      rwa [show 6 + (n - 6) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 906) (by omega)
      rwa [show 906 + (n - 906) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, _, he⟩
