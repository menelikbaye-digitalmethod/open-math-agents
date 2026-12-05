import OMAReductions.R_OeisA227923_conjecture_3_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((n > 1) ∧ (n ≤ 1001))) || decide (0 < ((e % 643 : ℕ)) ∧ 0 < (n - ((e % 643 : ℕ))) ∧ ((e % 643 : ℕ)) + (n - ((e % 643 : ℕ))) = n ∧ (6 * ((e % 643 : ℕ)) - 1).Prime ∧ (12 * ((e % 643 : ℕ)) - 1).Prime ∧ (6 * (n - ((e % 643 : ℕ))) + 1).Prime ∧ (6 * (n - ((e % 643 : ℕ))) + 5).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 643 900 1107339981215705953899768554512204406539646794834278418077993818353429597269574435010718987100806915580502137830454962009130985767475915595968884242936554947345671848192835452292264709138828989541632285264582390662759708136268237705931678357358662028912202425420702001595080868573749275797537911046552332368301800107843655545356663772905494023577602314171424955410186364987671373500535077265505576414698118950824627591081438593119895138956860394871970193518863364774624263735098782149080678197670554802845210569611376205780327373775208035104626517948137417844067324743436126362296495635589600229388919694154918007246922974611569204316787294331712724888129537429199534724307985121207365220621825646121470624203860538620297333751039178773281306701707989332922426764325127269855455202918617893342128069418719376715810800551957837936735492105263284536960454905699990109385523334402888966338046966542473053791462246916311099558411069733329368405498929414314198325054548774963890588054508908997654717714027815422935060521051306029688103076265575097510830088217370979831166223054824193934139349231335931787379027015172272991062375143091711582317280823185081050583904559027660408934160388020880383564839763192049759796233205535488771661260574726631415853991307648093433242897623397430646525245428172785882250973044027373907807268117056732471206692855532115121050565880956656505152323536821980662978125081146722903006343594084917322398301459053900416930710813959461921740153597611551304827173153009830607548281033263469460665434853361764956814421242181853974679209904339261453506601194283076896047884051744933448421222792329321628657280406394231569467549345688204684464980761557849056607434887154027330647990232241465238344157249470005613595432938682635394274609779578990168327642362776137385257762218663673349409050347654571782882927845872204526752305656580178013605084900254189780524304768331317322417780697029415847217038668364892612502747803669086171435095466200138166297133959130244350664391642894084420132372762992365384357780074436445040757686572695026482855884168388016496868749635848797680239311224512110662315741096230377194143099032054993606285358257594064486275954130456940812592547771377582114574677010745661878664905537289011508542915650356562473912586250088748120695644340591233062418601062640232979205290520559540336003852932039444752358467256800891417636533001451081034562833015803006455054436999177364785394316240558533143599061997158282290179587950521159724464544025973880763147336659921574206251843682874300263060544 2 = true ∧ goW P 643 100 1453718199917177269851623030568096313830733139855412600905981639855098173048510412285670803567993663385076559280526622922787038959455134931816562127925723693660614577696045617761648600800921524133163404275091919075195682750722202211651277394549454265998013338251530838806424393859 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R1.H1 := by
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
  · exact ⟨_, _, he⟩
