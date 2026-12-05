import OMAReductions.R_oeis_a219966_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((11 < n) ∧ (n ≤ 1011))) || decide ((n - ((e % 104 : ℕ)) - n % 2 * ((e % 104 : ℕ))) + ((e % 104 : ℕ)) + (n % 2) * ((e % 104 : ℕ)) = n ∧ 2 * ((e % 104 : ℕ)) ≤ n ∧ Nat.Prime (n - ((e % 104 : ℕ)) - n % 2 * ((e % 104 : ℕ))) ∧ Nat.Prime ((e % 104 : ℕ)) ∧ Nat.Prime (((e % 104 : ℕ)) + 6))

set_option maxRecDepth 100000 in
theorem hgo : goW P 104 900 354046757159115101798348527709447520097551647152281923430322181812728253903907403015820475081874027653260567415390667353876975857899042327143135748113458063567260630265381704327614479738203592302705307594403354021803167702233081838829773348931388581865080011359336374563019598547144978164702521091165049474219430085289288951062368689952761879026798292353544441433415758777096097077351253352664501839928173638315040264586793812441177723335972648399276268158904452271156073494752957652500872222803820733666345459110758976748290812245532756584333006598651663311180824678371365788796161292125665365100949659102933354403251011364980171732345410376022609766853446752593294014706600131376349284440243677520221158658808409261750160491598856213544893880653336577378583784844464316561546847159206260253296473008282376633283808089507119440012601712319013383327741671182965264532924974507722203605484603099786566224343205009607299829515638601973465500871443456793148864675705523192816784229600792631866323624100179878042956876544593138540489224000058937904455162884043954381567208872574750868064500947278943736630472579574354382648046665926800175561985337918608258645743316905555490048377871967377745550988199391008045121575351523466157657438048674803446720026704737397750549102124725438944422659370167678502922952983557920558783930885780662877415891828834231644597147200015483622353418996391305551193234932421056429578882639063525969856659371866978433020046388258734842861937169818728144303947082485540867800229032862554600169198199615705144081986826885548038994891285330381942713061209640082699247489729924995763804991414923752397707951958037086236151477901183452677380535932002021985194548193817561920093584829640652972717838748218466768156864302524126883069135120637812253333827615614625621548096751347340192623874121190349 12 = true ∧ goW P 104 100 346066302899862283322398193405762174615627301398542693846244675887485706349521529756479176585220907299081589402733957154255270888483661176520782526482701374463965645470329364581935787239388980581943053 912 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a219966_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 912
    · have := goWS _ _ _ _ _ hgo.1 (n - 12) (by omega)
      rwa [show 12 + (n - 12) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 912) (by omega)
      rwa [show 912 + (n - 912) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
