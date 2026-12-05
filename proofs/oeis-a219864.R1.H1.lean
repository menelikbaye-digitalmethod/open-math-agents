import OMAReductions.R_oeis_a219864_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((7 < n) ∧ (n ≤ 1007))) || decide (((e % 332 : ℕ)) + (n - ((e % 332 : ℕ))) = n ∧ Nat.Prime ((e % 332 : ℕ)) ∧ Nat.Prime (2 * ((e % 332 : ℕ)) * (n - ((e % 332 : ℕ))) + 1))

set_option maxRecDepth 100000 in
theorem hgo : goW P 332 900 223156739141413862124651620992825446130662274658850994524662714764392162215212090442477836222340419348613768894408472460215705266277661237340646288177518058959193906929507736460986198880638382170136506123924947478305359341157981332677029183615450391343354920594790443184356642732072387044121589709516236712419232713965036297562273406819214089130512690572590714712876760590830983768789277102605674446673472713736142474616493613870409905131128182553024811858130791144418976783206818657654429274454665686766316272080364120654753145591344359929238214331019227360704064709509023335065618401724971225903733130198529401242646042976175486495788645511418742866038742093461170661009905985059447114201156843381809124302681731414778037505339688950094716603041129602039435644131085430343977921819361588409373169254811746691793249896775606555270358491623228188166173691457445707679924601660153650578997140161951851522727908086047865522203321006646817536302637246507760792632084555674726863836031399259665472988042111885643632773821640662472931706269194741188146032455443876259593667632920254120532452374235539041235404862958262141599281148420406219825291370965960059152855345959761709348379054384242916472975977026847658393288159420614138802093275755713810207946393810034631993624464570881335981603975460756657400239401013740701341479958507631045303796277518555115960088088678856783643899195499472103955525689148869964522190850196663134643545707494794117439905528610552500543692669829489491898799155740287906662414953810206942910021935446276344909676856820588259055459019518074099318733664984121609476437100453499760682878009333866951787838133348433444321706087576743799425464637714839272858958954448796546186898796901810864037621010529252827751039454758318979591151515605586079957822538010335106040945788766933398995029695623599446994045391823796338369414755833736958167950225456118275343244759068029616502837196963739227224523850751758103857846506311001308409753639301808199064450321135294780983482156456195307693582466512100892372708034721648345385748113350097475310174420158251611086591377353999435228265471180478638703222331602768778647166659450336946247234468265463557959415040157933556193335723202139876083548835125004738643642519867938755632004010962396601000018272766347723 8 = true ∧ goW P 332 100 7982239491483584390590126460784839964683111697789118522903962990066284033957727170913091986241105988519604319560257373148727205256552406768696835845056593104676845861917354977254929936168396921945194665567593451498916106187764495651161457521010040855 908 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a219864_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 908
    · have := goWS _ _ _ _ _ hgo.1 (n - 8) (by omega)
      rwa [show 8 + (n - 8) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 908) (by omega)
      rwa [show 908 + (n - 908) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
