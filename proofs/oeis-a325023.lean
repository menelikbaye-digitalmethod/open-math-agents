import OMAStatements.S_oeis_a325023

/-!
# A fivefold perfect counterexample to A325023

The witness is the fivefold perfect number of Carmichael (1911), identifier 5.0944123 in the Multiply Perfect Numbers database of Achim Flammenkamp (https://wwwhomes.uni-bielefeld.de/achim/mpn.html). Its divisor count is 3195666432. Both the witness and its divisor count are 2 modulo 5, so five divides their difference and does not divide the divisor count. Multiplicativity certifies both divisor statistics from the prime factorization.

Source: https://oeis.org/A325023
-/

-- Credit: @KoaOkano

namespace A325023Counterexample

private def Values (n s t : ℕ) : Prop :=
  ArithmeticFunction.sigma 1 n = s ∧ ArithmeticFunction.sigma 0 n = t

private theorem base : Values 1 1 1 := by
  constructor <;> simp

private theorem extend {n s t : ℕ} (h : Values n s t) (p e m u v : ℕ)
    (hp : p.Prime) (hc : (p ^ e).Coprime n) (hm : p ^ e * n = m)
    (hu : (∑ k ∈ Finset.range (e+1), p ^ k) * s = u) (hv : (e+1)*t = v) :
    Values m u v := by
  subst m u v
  constructor
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, h.1]
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp, h.2]

private theorem factor1 : Values 4398046511104 8796093022207 43 :=
  extend base 2 42 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor2 : Values 7011906707722862592 21035715725119685188 602 :=
  extend factor1 3 13 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor3 : Values 117849116036698151583744 412468313938146787166304 3612 :=
  extend factor2 7 5 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor4 : Values 14259743040440476341633024 54858285753773522693118432 10836 :=
  extend factor3 11 2 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor5 : Values 185376659525726192441229312 768016000552829317703658048 21672 :=
  extend factor4 13 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor6 : Values 66920974088787155471283781632 292614096210627970045093716288 65016 :=
  extend factor5 19 2 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor7 : Values 2074550196752401819609797230592 9363651078740095041442998921216 130032 :=
  extend factor6 31 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor8 : Values 85056558066848474604001686454272 393273345307083991740605954691072 260064 :=
  extend factor7 41 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor9 : Values 3657431996874484407972072517533696 17304027193511695636586662006407168 520128 :=
  extend factor8 43 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor10 : Values 223103351809343548886296423569555456 1072849685997725129468373044397244416 1040256 :=
  extend factor9 61 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor11 : Values 18517578200175514557562603156273102848 90119373623808910875343335729368530944 2080512 :=
  extend factor10 83 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor12 : Values 2351732431422290348810450600846684061696 11535279823847540592043946973359171960832 4161024 :=
  extend factor11 127 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor13 : Values 383332386321833326856103447938009502056448 1891785891110996657095207303630904201576448 8322048 :=
  extend factor12 163 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor14 : Values 117683042600802831344823758516968917131329536 582670054462186970385323849518318494085545984 16644096 :=
  extend factor13 307 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor15 : Values 38953087100865737175136664069116711570470076416 193446458081446074167927518040081740036401266688 33288192 :=
  extend factor14 331 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor16 : Values 16788780540473132722483902213789302686872602935296 83568869891184704040544687793315311695725347209216 66576384 :=
  extend factor15 431 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor17 : Values 5023354236734425568761685897485683467636464651666980864 25050353731971853329081553978860817887975542903392960512 199729152 :=
  extend factor16 547 2 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor18 : Values 3079316147118202873650913455158723965661152831471859269632 15380917191430717944056074143020542183216983342683277754368 399458304 :=
  extend factor17 613 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor19 : Values 3365692548800195740900448406488485294467640044798742181707776 16826723407425205430797345112464473148439379776895505863278592 798916608 :=
  extend factor18 1093 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor20 : Values 32711165881789102405811458062661588576930993595398975264017874944 163555751520172996787350194493154679002830771431424316991067914240 1597833216 :=
  extend factor19 9719 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem factor21 : Values 68688966922031309945174465761834751373920047004215278394826366933532672 343444834610156549725872328809173756869600235021076391974131834667663360 3195666432 :=
  extend factor20 2099863 1 _ _ _ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev witness : ℕ := 68688966922031309945174465761834751373920047004215278394826366933532672

open OMA.S_oeis_a325023 in
theorem fails : IsTerm witness ∧ ¬ sigma witness ∣ witness * tau witness := by
  have hs : sigma witness = 343444834610156549725872328809173756869600235021076391974131834667663360 :=
    (ArithmeticFunction.sigma_one_apply witness).symm.trans factor21.1
  have ht : tau witness = 3195666432 :=
    (ArithmeticFunction.sigma_zero_apply witness).symm.trans factor21.2
  unfold IsTerm
  rw [hs, ht]
  decide +kernel

end A325023Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325023.main) := by
  intro h
  obtain ⟨yes, no⟩ := A325023Counterexample.fails
  exact no ((Set.ext_iff.mp h _).mp yes).2.2.1
