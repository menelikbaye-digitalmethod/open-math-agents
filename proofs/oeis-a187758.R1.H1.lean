import OMAReductions.R_oeis_a187758_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((4 < n) ∧ (n ≤ 1004))) || decide (0 < ((e % 231 : ℕ)) ∧ 0 < (n - ((e % 231 : ℕ))) ∧ ((e % 231 : ℕ)) + (n - ((e % 231 : ℕ))) = n ∧ (2 * ((e % 231 : ℕ)) - 3).Prime ∧ (2 * ((e % 231 : ℕ)) + 3).Prime ∧ (6 * (n - ((e % 231 : ℕ))) + 1).Prime ∧ (6 * (n - ((e % 231 : ℕ))) + 5).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 231 900 101336574511381603064882490036704089961153697094570586230226476378307819087153994939642144327032365285965955310043316202940913120049550203000103475922663110261314964668928670863708459251218097099612890777724213814237678384709689230706751524367111121353096041687550995523340512688796558142851228246250167146485656639577654129658208290066330821451673687850806988432667155343246740389093517170497257104347868274054637337732388438598315503529835820088143583398874571645868250202824325150273446603448927468772037874124920621045803234854584949425962131148475203075659927226697748653027371122698194339606536474431812189639941843713310981876538099015022535944410705080441998003014130347178249108934444099140997760137749791651611430337106314441899695149373935002248329867243937732237448456121951747624213098241164573126686903883804914092205637224772919526366417727560302385806003095756131926362291032063840197702560688703263518056850423738425316877342392466967729894544259848940046387628981930951391679918753413117954184164168613054688634927261865625258054783181218440001624962443696267850938556445147356540850767213627849260002527300069345870316125397205029618438666862634485599648170238278129650199221922795239653924137264964461548409967199062655637959485700639128871272019530638550259690669981725986682392178268410728098719949170231066801958713128856664724912107376061887687533653624895026852049773033410172053835848082745278882949695952885270947534198555067850031385121923017632032408401754028646704469754025200314131316211877403726447640637059418007810264769953370621638718322925457715252152041618965630854173186709876251682894660769849005584853056829627565573836801613514581687132332970839930691113088550350481803585410089928875734459238876975468688139422290002293864300624755610237592749900953275246227693713084119693050566471627416595896919634456312862236637356593115767605799040728766539820708027421781450332493958307758660585224765807312877160215661036690481692128643674039945994834342366916137185810837276655295680227089316706636284755509640421644076228622139558143105886117337070017129364924951987175570897725114402946238330 5 = true ∧ goW P 231 100 17144130600075784269275466379917527109078403644255487865701480220522533104567419641481267948884827498051692721834756835840600393698755739451752131656231232043026691422739048047167584229260311102930805261726634592187083097038402214457358 905 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a187758_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 905
    · have := goWS _ _ _ _ _ hgo.1 (n - 5) (by omega)
      rwa [show 5 + (n - 5) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 905) (by omega)
      rwa [show 905 + (n - 905) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
