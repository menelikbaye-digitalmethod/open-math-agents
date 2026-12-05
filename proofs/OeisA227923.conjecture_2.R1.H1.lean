import OMAReductions.R_OeisA227923_conjecture_2_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((n > 4) ∧ (n ≠ 13) ∧ (n ≤ 1004))) || decide (1 < ((e % 265 : ℕ)) ∧ 1 < (n - ((e % 265 : ℕ))) ∧ ((e % 265 : ℕ)) ≠ (n - ((e % 265 : ℕ))) ∧ ((e % 265 : ℕ)) + (n - ((e % 265 : ℕ))) = n ∧ (6 * ((e % 265 : ℕ)) - 1).Prime ∧ (12 * ((e % 265 : ℕ)) - 1).Prime ∧ (6 * (n - ((e % 265 : ℕ))) - 1).Prime ∧ (6 * (n - ((e % 265 : ℕ))) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 265 900 103292442955649455830181082283053593350439887465588759070289266032714099598586901297174762632300381493556916110252154458556420959833427169708246138699159698899123817838494726987910721232156920212919418734546621938713434535371652650032420981779965205075098466002684776480964040555257143203564431635637214118732887067274883882485008418227780244681392621535755293028272898176042556643227170212126711166464662340833175902208200732720892607654934665059602923871430743288048628698419643413810348373861854932651222196291341820177988412468318188713584320128931887208575588847140192345369456111578734636649271514193843526057410783167221341174960117127082047991263554473202199483089330406170196334933209044138716090641567616630300103977978774728849800263727826230291859401543544561890457229997524097551098882961971730369263806571922887920795871604211509874738186821808410578216256705325514923368797779342686719677918397693142485617426348850762621237062189606460177907863088628886528779937512911396960816612405921473516852725769603028318209836176558500453200975938717543005046493479132552905559155486637441750222264967272946029445206034350362253217810507024228412915923817300436269751795962334356538532825124692227018971907463747912485219408976326309730502557055869320615080068902527198826969421642227316724800645759201807593897123421405989321179887906518363110950460257818416033743241970662770393153124368336418403359121507292470052771868814072819967833177472209510138194033927032947077090943619789841789331501988481299828379842454188630179339790180422138961577582100665514571540018077082508235364613422761609203616404793355459118123541170991849323879597486806677425148635502868122252421421197907290453507585798561025445217184745908226194181094230170194082396263466632291144895919580526959704567182932153299456631084274229177678734527142216173156214750713935361687046692942424649192753374244960629253621171885203927754527621982371430339867452558245299984636608957533780466616050885656878146990508934946850568836056229376480446768176498874295021405027681579709557282061218948145174434378687003748156368177456483963136035834213873549755500106840030731006700002416632418294327818923722795372137 5 = true ∧ goW P 265 100 23287449920514804404883302467822447728559922533736275041770594519019102754869848586927661783156214202708038850395803516847036434287592807063742671555996064516101915692235539241475282429557570074194623334902492943907320132316193167641198756787 905 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_2_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 905
    · have := goWS _ _ _ _ _ hgo.1 (n - 5) (by omega)
      rwa [show 5 + (n - 5) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 905) (by omega)
      rwa [show 905 + (n - 905) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, he⟩
