import OMAReductions.R_oeis_a199800_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((11 < n) ∧ (n ≤ 1011))) || decide (0 < ((e % 111 : ℕ)) ∧ n = (n - ((e % 111 : ℕ))) + ((e % 111 : ℕ)) ∧ (n - ((e % 111 : ℕ))).Prime ∧ (6 * ((e % 111 : ℕ)) - 1).Prime ∧ (6 * ((e % 111 : ℕ)) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 111 900 16706005701918400307058083191720876899611166171198226597098969469409151202629835111700909114367801994129888229549865704699344071546534705594338663373816128298027931487482113617581917391391570709925260503865475080917151705235813419732000824857770364600615354613875893954030419601916467709149278581579677245849992032655283601821789927408785890248017129610635798019415244333061501614211567026518331717011355471760309632283467320996814385654818523164760509026106619613986196379436568249778278176868725024563899353550125050909142198834951175270918632520779184476069085365088008867539540602891648611280839685132649832604180018722419579443248529956284595700942981552602155059395911287777980826156762668476091593301269803618858241380459450416034993536394726451295994789813187958987045945621952559712022532471646046886903181648412914880042341861191494399704557304858722010491517279523870385148132116922449944648588919668068138301046209648092336619272389622795321129829383488688570167539083015477298096597380525547868250033914335862533597527136681919160905626738668809049699125396339442256580920969450915824260490996074994336663723610359522007364313017609792309065276283616002637325814364875703338169587152836319590057652398885872827130653247255829374992242043460281226579876064878831642412496736935278692374217802799383586193223084832198112974990695354928353566771738057309860811149321331648826324423319103329119767460572309459265082102724168827000536475619652552704803297595035318840058374690324560832715954293841670815319592879819908820028214124136635045462217934039365089731207756391983978665304837508813093416080903526650577633977996058623371478411373863291399632391450552922689724621411063398396336042593689690217829119349394841736035529876166655152595489573357148035579147245786529236639764779485774348798461936666379219102120798934370145103700 12 = true ∧ goW P 111 100 61683637312787489139748389326809771733391031136477287281810289750857061247135203395578285013067697746189169589130788465486996178706641760714395791991183912560248097920083194983727555228678508351948190218 912 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a199800_R1.H1 := by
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
