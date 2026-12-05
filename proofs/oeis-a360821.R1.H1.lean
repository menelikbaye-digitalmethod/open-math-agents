import OMAReductions.R_oeis_a360821_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((1 < n) ∧ (n ≠ 7) ∧ (n ≤ 886))) || decide (Nat.Prime (((e % 891 : ℕ)) ^ 2 + 1) ∧ n ^ 2 < ((e % 891 : ℕ)) ^ 2 + 1 ∧ ((e % 891 : ℕ)) ^ 2 + 1 < 2 * n ^ 2)

set_option maxRecDepth 100000 in
theorem hgo : goW P 891 885 4382965706535523660890665693151449585236230614613180809896695007094495916438858194016878343625117733017396501954922614117216550951564262408979425107741929335153106736030208744033721548649658082430610544551534397360645088667257818654210645230008428573644067936140909522645159789826756139956675303423584532787757178850864684501325813527600196758211549698357603588499152891447181332017743845140396858056749734851054822040988045753274334267919844156200200756797195737527079741047804789889165973713621985852250400777068523875196086245768246904721094380823644802820450685306049273649759234219669807683599399239065284067847333314215565597699634107442266984688287328271160951679744170336602772635090637413381168817378545139874369006514573855447775455308746736482606997923666103460604555125178126495542262706236483745726577233938263679071921493130340394062903494877896371267367377875559390159958908842665741890035217389042962146906055153387419167008246050776464054281517584589804346606122121315432702177947189359404089047035293403261470658436827126932306016124944066331479766417193854663996069413739804179916313539565921306165215896744675768560387589938749663097295253321963826022111624140860291010697561623578117211550019874358384165107039864661610436872957820357736500933636893127789831787818893026162782242894834531312727730219777012494158633243286727265646116914666286115183209083060634364958991188730150019342016204037470253707302154134416376023810035917656574467441108850436964329446761560628294102651384019282653878998311165439174560824247474875328302203848767958413144766623753371300272517840545408822335253584642126578063632085184931346086822446778358224297777708064041270894796108038260497913261368486184617095188194005252266244776357624667552916226878076287224473845894859651728512848378830125934716855860958991965184248559761021241391608311575414796462488403721651172691407739725303583275698286338690470506603367982563356036973526133466648795914968218783110527962639552691418374166846821988391017690166988148836234771196250660974983646777205715101865899577982043567139332496551504877457716160963601847049160111878347319112525997904599750092703746589416656514683510975958072404318240213930707681638624024457928539209550058708503722663696318174145885884327900375914725426589524271964417716240728721647337341082950854638704487916851145853290644782113738422231964242564602468525495319831393442117219505613743469976243752198483564432091815210792575523387527908337019214820460907887376228958419815447594368393996819919162515486091651337042237390592077328355587025272714298626106133749040410283370031517914677016556 2 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a360821_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have := goWS _ _ _ _ _ hgo (n - 2) (by omega)
    rwa [show 2 + (n - 2) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, he⟩
