module

public import LeapsInBounds.Proofs.BookRamsey611.PairBudget
public import LeapsInBounds.Proofs.BookRamsey611.NeighborCertificates

@[expose] public section

/-!
# Certificates for the shared pair budget

Each entry gives a histogram and two occupied, distinct degree classes.
For every allowed integer pair deficit, both edge colors exceed the budget
left after reserving the parity deficits of all other vertices.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

abbrev PairBudgetCertificate := List ℕ × ℤ × ℤ

def pairCertificateProfile (c : PairBudgetCertificate) : Profile :=
  profileDeviations.zip c.1

def pairBudgetCertificates : List PairBudgetCertificate := [
  ([0, 0, 0, 0, 0, 7, 0, 0, 0, 28], 0, 2),
  ([0, 0, 0, 0, 5, 3, 1, 0, 0, 26], 0, 1),
  ([0, 0, 0, 0, 6, 5, 0, 0, 0, 24], 0, 2),
  ([0, 0, 0, 0, 7, 2, 1, 0, 0, 25], 0, 3),
  ([0, 0, 0, 0, 10, 4, 0, 0, 0, 21], 0, 1),
  ([0, 0, 0, 0, 11, 1, 1, 0, 0, 22], 0, 2),
  ([0, 0, 0, 0, 15, 0, 1, 0, 0, 19], 0, 1),
  ([0, 0, 0, 0, 16, 2, 0, 0, 0, 17], 0, 2),
  ([0, 0, 0, 0, 20, 1, 0, 0, 0, 14], 0, 1),
  ([0, 0, 0, 1, 1, 6, 0, 0, 0, 27], -1, 2),
  ([0, 0, 0, 1, 5, 5, 0, 0, 0, 24], -1, 2),
  ([0, 0, 0, 1, 6, 2, 1, 0, 0, 25], -1, 2),
  ([0, 0, 0, 1, 10, 1, 1, 0, 0, 22], -1, 2),
  ([0, 0, 0, 1, 11, 3, 0, 0, 0, 20], -1, 2),
  ([0, 0, 0, 1, 12, 0, 1, 0, 0, 21], 0, 3),
  ([0, 0, 0, 1, 15, 2, 0, 0, 0, 17], -1, 2),
  ([0, 0, 0, 2, 0, 6, 0, 0, 0, 27], -1, 2),
  ([0, 0, 0, 2, 5, 2, 1, 0, 0, 25], -1, 2),
  ([0, 0, 0, 2, 6, 4, 0, 0, 0, 23], -1, 2),
  ([0, 0, 0, 2, 7, 1, 1, 0, 0, 24], 0, 3),
  ([0, 0, 0, 2, 10, 3, 0, 0, 0, 20], -1, 2),
  ([0, 0, 0, 2, 11, 0, 1, 0, 0, 21], 0, 3),
  ([0, 0, 0, 2, 16, 1, 0, 0, 0, 16], -1, 2),
  ([0, 0, 0, 2, 20, 0, 0, 0, 0, 13], 0, 1),
  ([0, 0, 0, 3, 1, 5, 0, 0, 0, 26], -1, 2),
  ([0, 0, 0, 3, 5, 4, 0, 0, 0, 23], -1, 2),
  ([0, 0, 0, 3, 6, 1, 1, 0, 0, 24], -1, 2),
  ([0, 0, 0, 3, 10, 0, 1, 0, 0, 21], -1, 3),
  ([0, 0, 0, 3, 11, 2, 0, 0, 0, 19], -1, 2),
  ([0, 0, 0, 3, 15, 1, 0, 0, 0, 16], -1, 2),
  ([0, 0, 0, 4, 0, 5, 0, 0, 0, 26], -1, 2),
  ([0, 0, 0, 4, 5, 1, 1, 0, 0, 24], -1, 2),
  ([0, 0, 0, 4, 6, 3, 0, 0, 0, 22], -1, 2),
  ([0, 0, 0, 4, 7, 0, 1, 0, 0, 23], 0, 3),
  ([0, 0, 0, 4, 10, 2, 0, 0, 0, 19], -1, 2),
  ([0, 0, 0, 5, 1, 4, 0, 0, 0, 25], -1, 2),
  ([0, 0, 0, 5, 5, 3, 0, 0, 0, 22], -1, 2),
  ([0, 0, 0, 5, 6, 0, 1, 0, 0, 23], 0, 3),
  ([0, 0, 0, 5, 11, 1, 0, 0, 0, 18], -1, 2),
  ([0, 0, 0, 5, 15, 0, 0, 0, 0, 15], 0, 1),
  ([0, 0, 0, 6, 0, 4, 0, 0, 0, 25], -1, 2),
  ([0, 0, 0, 6, 5, 0, 1, 0, 0, 23], -1, 3),
  ([0, 0, 0, 6, 6, 2, 0, 0, 0, 21], -1, 2),
  ([0, 0, 0, 6, 10, 1, 0, 0, 0, 18], -1, 2),
  ([0, 0, 0, 7, 1, 3, 0, 0, 0, 24], -1, 2),
  ([0, 0, 0, 7, 5, 2, 0, 0, 0, 21], -1, 2),
  ([0, 0, 0, 8, 0, 3, 0, 0, 0, 24], -1, 2),
  ([0, 0, 0, 8, 6, 1, 0, 0, 0, 20], -1, 2),
  ([0, 0, 0, 8, 10, 0, 0, 0, 0, 17], 0, 1),
  ([0, 0, 0, 9, 1, 2, 0, 0, 0, 23], -1, 2),
  ([0, 0, 0, 9, 5, 1, 0, 0, 0, 20], -1, 2),
  ([0, 0, 0, 10, 0, 2, 0, 0, 0, 23], -1, 2),
  ([0, 0, 0, 11, 1, 1, 0, 0, 0, 22], -1, 2),
  ([0, 0, 0, 11, 5, 0, 0, 0, 0, 19], 0, 1),
  ([0, 0, 0, 12, 0, 1, 0, 0, 0, 22], -1, 2),
  ([0, 0, 1, 0, 2, 5, 0, 0, 0, 27], -2, 1),
  ([0, 0, 1, 0, 7, 1, 1, 0, 0, 25], -2, 1),
  ([0, 0, 1, 0, 8, 3, 0, 0, 0, 23], 0, 2),
  ([0, 0, 1, 0, 9, 0, 1, 0, 0, 24], -2, 3),
  ([0, 0, 1, 0, 12, 2, 0, 0, 0, 20], -2, 1),
  ([0, 0, 1, 1, 3, 4, 0, 0, 0, 26], -1, 2),
  ([0, 0, 1, 1, 7, 3, 0, 0, 0, 23], -2, 1),
  ([0, 0, 1, 1, 8, 0, 1, 0, 0, 24], -2, 3),
  ([0, 0, 1, 1, 13, 1, 0, 0, 0, 19], -1, 2),
  ([0, 0, 1, 1, 17, 0, 0, 0, 0, 16], -2, 1),
  ([0, 0, 1, 2, 2, 4, 0, 0, 0, 26], -2, 1),
  ([0, 0, 1, 2, 7, 0, 1, 0, 0, 24], -2, 1),
  ([0, 0, 1, 2, 8, 2, 0, 0, 0, 22], -1, 2),
  ([0, 0, 1, 2, 12, 1, 0, 0, 0, 19], -2, 1),
  ([0, 0, 1, 3, 3, 3, 0, 0, 0, 25], -1, 2),
  ([0, 0, 1, 3, 7, 2, 0, 0, 0, 22], -2, 1),
  ([0, 0, 1, 4, 2, 3, 0, 0, 0, 25], -2, 1),
  ([0, 0, 1, 4, 8, 1, 0, 0, 0, 21], -1, 2),
  ([0, 0, 1, 4, 12, 0, 0, 0, 0, 18], -2, 1),
  ([0, 0, 1, 5, 3, 2, 0, 0, 0, 24], -1, 2),
  ([0, 0, 1, 5, 7, 1, 0, 0, 0, 21], -2, 1),
  ([0, 0, 1, 6, 2, 2, 0, 0, 0, 24], -2, 1),
  ([0, 0, 1, 7, 3, 1, 0, 0, 0, 23], -1, 2),
  ([0, 0, 1, 7, 7, 0, 0, 0, 0, 20], -2, 1),
  ([0, 0, 1, 8, 2, 1, 0, 0, 0, 23], -2, 1),
  ([0, 0, 1, 10, 2, 0, 0, 0, 0, 22], -2, 1),
  ([0, 0, 2, 0, 0, 4, 0, 0, 0, 29], 0, 2),
  ([0, 0, 2, 0, 4, 3, 0, 0, 0, 26], -2, 1),
  ([0, 0, 2, 0, 10, 1, 0, 0, 0, 22], 0, 2),
  ([0, 0, 2, 0, 14, 0, 0, 0, 0, 19], -2, 1),
  ([0, 0, 2, 1, 5, 2, 0, 0, 0, 25], -1, 2),
  ([0, 0, 2, 1, 9, 1, 0, 0, 0, 22], -2, 1),
  ([0, 0, 2, 2, 0, 3, 0, 0, 0, 28], -1, 2),
  ([0, 0, 2, 2, 4, 2, 0, 0, 0, 25], -2, 1),
  ([0, 0, 2, 3, 5, 1, 0, 0, 0, 24], -1, 2),
  ([0, 0, 2, 3, 9, 0, 0, 0, 0, 21], -2, 1),
  ([0, 0, 2, 4, 0, 2, 0, 0, 0, 27], -1, 2),
  ([0, 0, 2, 4, 4, 1, 0, 0, 0, 24], -2, 1),
  ([0, 0, 2, 6, 0, 1, 0, 0, 0, 26], -1, 2),
  ([0, 0, 2, 6, 4, 0, 0, 0, 0, 23], -2, 1),
  ([0, 0, 3, 0, 2, 2, 0, 0, 0, 28], 0, 2),
  ([0, 0, 3, 0, 6, 1, 0, 0, 0, 25], -2, 1),
  ([0, 0, 3, 1, 1, 2, 0, 0, 0, 28], -2, 1),
  ([0, 0, 3, 2, 2, 1, 0, 0, 0, 27], -1, 2),
  ([0, 0, 3, 2, 6, 0, 0, 0, 0, 24], -2, 1),
  ([0, 0, 3, 3, 1, 1, 0, 0, 0, 27], -2, 1),
  ([0, 0, 3, 5, 1, 0, 0, 0, 0, 26], -2, 1),
  ([0, 0, 4, 1, 3, 0, 0, 0, 0, 27], -2, 1),
  ([0, 1, 0, 0, 3, 3, 0, 0, 0, 28], -3, 0),
  ([0, 1, 0, 0, 9, 1, 0, 0, 0, 24], -3, 2),
  ([0, 1, 0, 0, 13, 0, 0, 0, 0, 21], -3, 0),
  ([0, 1, 0, 1, 4, 2, 0, 0, 0, 27], -3, 2),
  ([0, 1, 0, 1, 8, 1, 0, 0, 0, 24], -3, 0),
  ([0, 1, 0, 2, 3, 2, 0, 0, 0, 27], -3, 0),
  ([0, 1, 0, 3, 4, 1, 0, 0, 0, 26], -3, 2),
  ([0, 1, 0, 3, 8, 0, 0, 0, 0, 23], -3, 0),
  ([0, 1, 0, 4, 3, 1, 0, 0, 0, 26], -3, 0),
  ([0, 1, 0, 6, 3, 0, 0, 0, 0, 25], -3, 0),
  ([0, 1, 1, 0, 1, 2, 0, 0, 0, 30], -3, 2),
  ([0, 1, 1, 0, 5, 1, 0, 0, 0, 27], -3, 0),
  ([0, 1, 1, 1, 0, 2, 0, 0, 0, 30], -3, 0),
  ([0, 1, 1, 2, 1, 1, 0, 0, 0, 29], -3, 2),
  ([0, 1, 1, 2, 5, 0, 0, 0, 0, 26], -3, 0),
  ([0, 1, 1, 3, 0, 1, 0, 0, 0, 29], -3, 0),
  ([0, 1, 1, 5, 0, 0, 0, 0, 0, 28], -3, 0),
  ([0, 1, 2, 1, 2, 0, 0, 0, 0, 29], -3, 0),
  ([0, 2, 0, 1, 1, 0, 0, 0, 0, 31], -3, 0)
]

def pairCertificateOK (c : PairBudgetCertificate) : Bool :=
  let p := pairCertificateProfile c
  let (x,y) := c.2
  decide (p.map Prod.fst = profileDeviations ∧ (p.map Prod.snd).sum = 35 ∧
    profileTotal p deviationCost ≤ 70 ∧ profileTotal p id % 2 = 0 ∧
    profileOddCount p ≤ profileDeficitBudget p ∧ x ≠ y) &&
  ((p.any fun row => decide (row.1 = x ∧ 0 < row.2)) &&
    ((p.any fun row => decide (row.1 = y ∧ 0 < row.2)) && pairIncompatible p x y))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pairBudgetCertificates_checked : pairBudgetCertificates.all pairCertificateOK = true := by
  decide +kernel

theorem pairCertificate_sound {c : PairBudgetCertificate} (hc : pairCertificateOK c = true) :
    pairCertificateProfile c ∈ parityProfiles ∧ passesPairBudget (pairCertificateProfile c) = false := by
  dsimp only [pairCertificateOK] at hc
  obtain ⟨hinfo, hrest⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hleft, hrest⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hright, hbad⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hkeys, hn, hcost, heven, hparity, hne⟩ := of_decide_eq_true hinfo
  have hinit := (mem_initialProfiles _).mpr ⟨hkeys, hn, hcost, heven⟩
  refine ⟨List.mem_filter.mpr ⟨hinit, decide_eq_true hparity⟩, ?_⟩
  cases hp : passesPairBudget (pairCertificateProfile c)
  · rfl
  · obtain ⟨⟨x,n⟩, hx, hchoiceX⟩ := List.any_eq_true.mp hleft
    obtain ⟨⟨y,m⟩, hy, hchoiceY⟩ := List.any_eq_true.mp hright
    obtain ⟨hex, hnx⟩ := of_decide_eq_true hchoiceX
    obtain ⟨hey, hmy⟩ := of_decide_eq_true hchoiceY
    change x = c.2.1 at hex
    change y = c.2.2 at hey
    change 0 < n at hnx
    change 0 < m at hmy
    subst x
    subst y
    have hrow := List.all_eq_true.mp hp _ hx
    have htest := List.all_eq_true.mp hrow _ hy
    simp [Nat.ne_of_gt hnx, Nat.ne_of_gt hmy, hne, hbad] at htest

def certifiedPairBudgetProfiles : List Profile :=
  pairBudgetCertificates.map pairCertificateProfile

def certifiedBothScreens : List Profile :=
  certifiedNeighborProfiles ++ certifiedPairBudgetProfiles

theorem certifiedPairBudgetProfiles_count : certifiedPairBudgetProfiles.length = 122 := by
  decide +kernel

/-- Sorted keys tagged by which certificate table supplied them. -/
def orderedCertificateKeys : List (Bool × ℕ) := [
  (true, 1330), (true, 93345), (true, 1679650), (true, 1680945),
  (true, 1772960), (true, 3359265), (true, 3360560), (true, 3452575),
  (false, 11757340), (true, 60512865), (true, 62192480), (true, 63872095),
  (true, 65551710), (true, 67231325), (true, 120933680), (true, 121025695),
  (true, 122612000), (true, 122613295), (true, 122705310), (true, 124292910),
  (true, 181445215), (true, 183124830), (true, 184804445), (true, 186484060),
  (true, 241866030), (true, 241958045), (true, 243545645), (true, 302377565),
  (true, 304057180), (true, 305736795), (false, 307416410), (true, 362798380),
  (true, 362890395), (false, 371195160), (true, 423309915), (true, 424989530),
  (false, 426669145), (true, 483730730), (true, 544242265), (false, 611380245),
  (false, 666854230), (false, 907039315), (false, 970818065), (false, 1211003150),
  (true, 2176829025), (true, 2178508640), (true, 2180188255), (true, 2181867870),
  (true, 2183547485), (true, 2237249840), (true, 2237341855), (true, 2238928160),
  (true, 2238929455), (true, 2239021470), (false, 2247326235), (true, 2297761375),
  (true, 2299440990), (true, 2301120605), (true, 2302800220), (true, 2358182190),
  (true, 2358274205), (true, 2359861805), (true, 2418693725), (true, 2420373340),
  (true, 2422052955), (true, 2479114540), (true, 2479206555), (false, 2487511320),
  (true, 2539626075), (true, 2541305690), (false, 2542985305), (true, 2600046890),
  (true, 2660558425), (false, 2783170390), (false, 2846949140), (false, 2902423125),
  (false, 3087134225), (true, 4353566000), (true, 4353658015), (true, 4355244320),
  (true, 4355245615), (true, 4355337630), (false, 4363642395), (true, 4414077535),
  (true, 4415757150), (true, 4417436765), (true, 4419116380), (true, 4474498350),
  (true, 4474590365), (true, 4476177965), (true, 4535009885), (true, 4536689500),
  (true, 4538369115), (true, 4595430700), (true, 4655942235), (true, 4657621850),
  (false, 4659301465), (false, 4723080215), (true, 4776874585), (false, 4778554200),
  (false, 4963265300), (false, 5018739285), (false, 5322703120), (false, 5562888205),
  (true, 6530393695), (true, 6532073310), (true, 6533752925), (true, 6535432540),
  (true, 6590814510), (true, 6590906525), (false, 6599211290), (true, 6651326045),
  (true, 6653005660), (true, 6654685275), (true, 6711746860), (true, 6772258395),
  (true, 6773938010), (false, 6839396375), (true, 6893190745), (false, 6894870360),
  (false, 7135055445), (false, 7198834195), (false, 7439019280), (true, 8707130670),
  (true, 8707222685), (false, 8715527450), (true, 8767642205), (true, 8769321820),
  (true, 8771001435), (true, 8828063020), (true, 8888574555), (true, 8890254170),
  (true, 9009506905), (false, 9011186520), (false, 9074965270), (false, 9130439255),
  (false, 9315150355), (true, 10883958365), (true, 10885637980), (true, 10887317595),
  (false, 10951096345), (true, 11004890715), (true, 11006570330), (true, 11125823065),
  (false, 11191281430), (false, 11246755415), (false, 11550719250), (false, 11790904335),
  (false, 13067412505), (true, 13121206875), (true, 13122886490), (true, 13242139225),
  (false, 13363071575), (false, 13426850325), (false, 13667035410), (true, 15237523035),
  (true, 15239202650), (false, 15302981400), (true, 15358455385), (false, 15543166485),
  (false, 17419297560), (true, 17474771545), (false, 17778735380), (false, 18018920465),
  (true, 19591087705), (false, 19654866455), (false, 19895051540), (false, 21771182615),
  (false, 24006751510), (false, 24246936595), (false, 26123067670), (true, 78364165425),
  (true, 78364257440), (true, 78365843745), (true, 78365845040), (true, 78424676960),
  (true, 78426356575), (true, 78428036190), (true, 78485097775), (true, 78485189790),
  (false, 78493494555), (true, 78545609310), (true, 78547288925), (true, 78548968540),
  (true, 78606030125), (true, 78666541660), (true, 78668221275), (true, 78787474010),
  (false, 78789153625), (false, 78852932375), (false, 78908406360), (false, 79093117460),
  (true, 80540993120), (true, 80542672735), (true, 80544352350), (true, 80601413935),
  (true, 80661925470), (true, 80663605085), (true, 80665284700), (false, 80729063450),
  (true, 80782857820), (true, 80784537435), (true, 80903790170), (false, 80969248535),
  (false, 81024722520), (false, 81328686355), (false, 81568871440), (true, 82717730095),
  (true, 82778241630), (true, 82779921245), (false, 82845379610), (true, 82899173980),
  (true, 82900853595), (true, 83020106330), (false, 83141038680), (false, 83204817430),
  (false, 83445002515), (true, 84894557790), (true, 84896237405), (true, 85015490140),
  (true, 85017169755), (false, 85080948505), (true, 85136422490), (false, 85321133590),
  (true, 87131806300), (false, 87197264665), (true, 87252738650), (false, 87556702485),
  (false, 87796887570), (true, 89248122460), (true, 89369054810), (false, 89432833560),
  (false, 89673018645), (false, 91549149720), (false, 93784718615), (false, 94024903700),
  (false, 95901034775), (false, 100252919830), (false, 156735046685), (true, 156788841055),
  (true, 156790520670), (true, 156909773405), (false, 156975231770), (true, 157030705755),
  (false, 157334669590), (false, 157574854675), (true, 158905157215), (true, 158906836830),
  (true, 159026089565), (true, 159147021915), (false, 159210800665), (false, 159450985750),
  (false, 161086931740), (true, 161142405725), (false, 161327116825), (true, 163258721885),
  (false, 163562685720), (false, 163802870805), (false, 165438816795), (false, 165679001880),
  (false, 169790701850), (false, 170030886935), (true, 235153005150), (false, 235216783900),
  (false, 235456968985), (false, 237333100060), (false, 239568668955), (false, 239808854040),
  (false, 241684985115), (false, 246036870170), (false, 315814837275), (true, 2821109954145),
  (true, 2821111633760), (true, 2821170373665), (true, 2821172053280), (true, 2821230886495),
  (true, 2821291306015), (false, 2821296344860), (true, 2821351818845), (false, 2821655782680),
  (false, 2821895967765), (true, 2823286689825), (true, 2823288369440), (true, 2823347202655),
  (true, 2823407622175), (true, 2823468135005), (false, 2823531913755), (false, 2823772098840),
  (true, 2825463518815), (true, 2825523938335), (false, 2825648229915), (true, 2827640254495),
  (false, 2827883798810), (false, 2828123983895), (false, 2830000114970), (false, 2834352000025),
  (true, 2899474118240), (true, 2899534537760), (false, 2899537896990), (false, 2899778082075),
  (true, 2901650853920), (false, 2901654213150), (false, 2903889782045), (false, 2904129967130),
  (false, 2906006098205), (false, 2910357983260), (false, 2980135950365), (true, 5642219814945),
  (false, 5644457063455), (true, 101559956668450), (true, 101559958348065), (true, 101560077600800),
  (true, 101560079280415), (true, 101560198533150), (true, 101560319465500), (true, 101562193916960),
  (true, 101562195596575), (true, 101562314849310), (true, 101564310233120), (true, 101564431165470),
  (true, 101566547481630), (true, 101638320832545)
]

set_option maxRecDepth 20000 in
private theorem orderedNeighborKeys :
    ((orderedCertificateKeys.filter Prod.fst).map Prod.snd) =
      certifiedNeighborProfiles.map profileKey := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem orderedPairKeys :
    ((orderedCertificateKeys.filter (fun row => !row.1)).map Prod.snd) =
      certifiedPairBudgetProfiles.map profileKey := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem certifiedBothScreens_keys_perm :
    (certifiedBothScreens.map profileKey).Perm (orderedCertificateKeys.map Prod.snd) := by
  have hperm := (List.filter_append_perm Prod.fst orderedCertificateKeys).map Prod.snd
  rw [List.map_append, orderedNeighborKeys, orderedPairKeys] at hperm
  rw [certifiedBothScreens, List.map_append]
  exact hperm

set_option maxRecDepth 20000 in
theorem certifiedBothScreens_nodup : certifiedBothScreens.Nodup := by
  have hsorted : (orderedCertificateKeys.map Prod.snd).IsChain (· < ·) := by decide +kernel
  rw [List.isChain_iff_pairwise] at hsorted
  exact List.Nodup.of_map profileKey (certifiedBothScreens_keys_perm.nodup_iff.mpr hsorted.nodup)

theorem certifiedPairBudgetProfiles_rejected {p : Profile} (hp : p ∈ certifiedPairBudgetProfiles) :
    p ∈ parityProfiles ∧ passesPairBudget p = false := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact pairCertificate_sound (List.all_eq_true.mp pairBudgetCertificates_checked c hc)

theorem certifiedBothScreens_count : certifiedBothScreens.length = 322 := by
  simp only [certifiedBothScreens, List.length_append, certifiedNeighborProfiles_count,
    certifiedPairBudgetProfiles_count]

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.pairBudgetCertificates_checked
#print axioms LeapsInBounds.Proofs.BookRamsey611.certifiedPairBudgetProfiles_rejected
#print axioms LeapsInBounds.Proofs.BookRamsey611.certifiedBothScreens_nodup
