import OMAReductions.R_oeis_a182481_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((0 < n) ∧ (n ≤ 1000))) || decide (0 < ((e % 135 : ℕ)) ∧ Nat.Prime (6 * ((e % 135 : ℕ)) * n - 1) ∧ Nat.Prime (6 * ((e % 135 : ℕ)) * n + 1))

set_option maxRecDepth 100000 in
theorem hgo : goW P 135 900 60613879035386271322932233646656340157891736498535765143235638164992554960881351526061656052495230334814902703525039436355090568653644889280889855255315501721526063049536402359684535616907866237415761619996657422239107728446543506745628251137801099618877029619826961382840880678682134635605167544242953831505586859960692648887563822986956591569242768579485560798693740326995108726401476506199067542269409370545816395730073279602655807130792695772032747882321682324787080832541370708649180549925800675303762269803207309861089857728201618193796023267171862768427478861706252988272654390357474917392537314583802793071591145517096867288930190081150737354308504631774123831004087307304699499945085713284868410305207297463533762283454312372643266533996134478723626465582203954270247904176199586695056648564713877632932681034805468507637614521814736704769753075834180314270318841663940441981504775748470115138559785591339426512632538619808309773441795371661011932768052714704018560080791523917542323535485459410497864955724173155564295841304096847502920363778381386072067392868825368371426357556635453625972948652259973261026631769542000746479985294640208619240700281399213391144413168744601191447524529914716271987262889267448259664130362847236293063097879671504596321053295850016541430320978533745655802858495450606784424242105224584703725232666335136897460928481536849068497396737735954203674613018147964749375846016778150662520893553640804351190470840852938043415440932434659330888348260170070468988658652632564072906894211043331822339506052396540009923034712395260750999460399673010154479199447821374696014413103977849014485343831704230817922652607484478869099995352053563606355461639240482331954049678632631406130848917307309374335404305739392298575679196063445344456376099103229266190370484878588718897904123059345507631139747098892571295299767095356961005491149750293969940975470311475155963165159459498598351843861 1 = true ∧ goW P 135 100 136406743925231174243479185633552650130286138473421057519574330623103686267427746272688998938896553583112084554447728890603074039543809496593363769527778898929852576302432082554408035955744942679249939169816910663 901 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a182481_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 901
    · have := goWS _ _ _ _ _ hgo.1 (n - 1) (by omega)
      rwa [show 1 + (n - 1) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 901) (by omega)
      rwa [show 901 + (n - 901) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, he⟩
