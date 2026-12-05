import OMAReductions.R_oeis_a229974_R1_H2_R1
import Mathlib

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

def pt : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | k + 1, a => pt k a * pt k (a + 2 ^ k)

theorem pt_fact : ∀ k a, pt k a * a.factorial = (a + 2 ^ k).factorial := by
  intro k
  induction k with
  | zero => intro a; simp [pt, Nat.factorial_succ]
  | succ k ih =>
    intro a
    rw [pt, mul_comm (pt k a), mul_assoc, ih, ih, pow_succ, mul_two, add_assoc]

def pf (K x : ℕ) : Bool :=
  if Nat.blt (2 ^ K) x && Nat.blt x ((2 ^ K + 1) * (2 ^ K + 1)) then Nat.beq (Nat.gcd x (pt K 0)) 1 else pr x

theorem pf_iff (K x : ℕ) : pf K x = true ↔ x.Prime := by
  unfold pf
  split
  · rename_i h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    have hF : pt K 0 = (2 ^ K).factorial := by simpa using pt_fact K 0
    rw [hF, Nat.beq_eq]
    generalize 2 ^ K = B at h ⊢
    have h1 : 1 < x := by nlinarith
    constructor
    · intro hg
      by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hl : x.minFac ≤ B := by
        by_contra hc
        have : (B + 1) * (B + 1) ≤ x.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      have := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial h4.pos hl)
      rw [hg] at this
      exact h4.one_lt.ne' (Nat.dvd_one.1 this)
    · intro hp
      exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by
        have := (hp.dvd_factorial).1 hd; omega)).symm)
  · exact pr_iff x

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pf_iff 15 x)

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

def P (n e : ℕ) : Bool := decide (¬ ((3 < n) ∧ (810 < n) ∧ (n ≤ 1800))) || decide (0 < ((e % 7 : ℕ)) ∧ 0 < ((e / 7 % 1783 : ℕ)) ∧ 0 < (n - ((e % 7 : ℕ)) - ((e / 7 % 1783 : ℕ))) ∧ ((e % 7 : ℕ)) + ((e / 7 % 1783 : ℕ)) + (n - ((e % 7 : ℕ)) - ((e / 7 % 1783 : ℕ))) = n ∧ (2 * ((e % 7 : ℕ)) - 1).Prime ∧ (2 * ((e % 7 : ℕ)) + 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 1783 : ℕ)) - 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 1783 : ℕ)) + 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 1783 : ℕ)) * (n - ((e % 7 : ℕ)) - ((e / 7 % 1783 : ℕ))) - 1).Prime ∧ (2 * ((e % 7 : ℕ)) * ((e / 7 % 1783 : ℕ)) * (n - ((e % 7 : ℕ)) - ((e / 7 % 1783 : ℕ))) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 12481 900 304041444395621226838816806157383498687167712338890206262032071122673967802903218002848719130440800311857949327306054443520287846075535427168473296719750083157371866852405384532221594161581525805799614006049770081609224861694309111334652400491075579081313542026203675096424985201293874756689097539384883892683515516721620035629891342825397042238537506417435517934111506622467939061808507925015845282669571318892570240725993548149211981259761741127236215471354195958159615096944758001433005074940271225183219044169178167734731456158145331902442038371941600453821393012187636246355131432368740024546713173981708802499784178277609731056218185012659872443840322072987562540552152464652149869605213772365281271721346780597834833578491658585709952391152812254226029219997758870355586980389921885105783674743743537871889467581708021494463249470170676821838931381180388369786868884302196888470853578308766687109426015971408808323841972635646460133854065989501111273360083282335834481180757782944903460006265433025249916290971179575598470767572903982139847421904548009244682661077720478425655047182988858078404287413424822817092466650272108663231844755697714624422743376193606532499449390207849633439604090456745512769612680103849595587299251404067087377104847548500138420360449349475080007228985366518772920606481419560908390159900744560881175973156476699099323932414867925264226912199200206688828508922741030475126187046019071188710745302250327814623407840086233960109170328890421512150180218633453239873387608909423091166675295769147131615726113530233437477813566375398861687892241399655785581372941843412912856220286207844781560238319032733735002939313695198771894812834173796866361916834196975910468512534930099891079404030762567483572050150641340591380031675584120696415468593707455606374679069255865135519698913990693516481452470188343694621963427983000106804587167376359288645280624958068100233234262200558990953794659027117124101898275833910626610050260198912978303733428267561210755989718189895559304264909025372926933533236998773832755813237593278014447653667912881015920246162016301033351569237993333235791303912152268116120251349382792481410604287119905491225260608175950722039468590111089919943749978885559580230799209923873859345833516616623304382500812702413435755736720750181153929032021379034848866762780677605885275974679396478225780618732483383330609000883093072982817258468545345916867295391872966779001168434637408677910510342759476893089165748669214700326176625044922675010048178847954220185142369906029000917531367881260037758812016936555658555361241103443844212705098920244998710891242928482643416399942970525113446664445077591715453985399159362028260567988530085864480066019255800619790313684205044592873380825974037790596216479717967383168542609050040729339504865637468242728591888125626652108610361684648138982036652049552130240609970723522789662735413316151612264469828253285146717382704105194163644253562925998608052544597828506638719062537310388648581101485196236700009541839741876738251479368348842455279528831516308746503229855742883572807675030498446659029861175609264585031708795312963015293142097463532686370854484564514280882616638235721443893744778076238343428969422798458166763653543669016241059333850965213838480406157762798433316360847507004668961013875117155901770043943199384930328587698097163488394743294641067559254878217670395549792118302961640421497456188062614525321504978230742965490628528543778277572612305421311042198903684919487824987111203382588500738322551178453566194092653510240160167452285860637687662985157145412106089015744788480652475790756736433828100736285874186848240394262723040453372998569559441033700947728790171645496687888316 811 = true ∧ goW P 12481 90 120727898537141875719540484632396693986725885992186540167223407529823708212125195768244506660719950277454053654079712268359357926082683872359339372507292145019796262931116914323651948755773645621643344534558763514594224850499529106401858149931539321991470327477495777283486884177162380024578007159260606997298998395278325398308112747049744422080165025923385175640737273 1711 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a229974_R1_H2_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 1711
    · have := goWS _ _ _ _ _ hgo.1 (n - 811) (by omega)
      rwa [show 811 + (n - 811) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 1711) (by omega)
      rwa [show 1711 + (n - 1711) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, _, he⟩
