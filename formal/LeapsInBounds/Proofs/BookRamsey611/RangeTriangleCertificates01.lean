module

public import LeapsInBounds.Proofs.BookRamsey611.TrianglePrunedCertificate
public import LeapsInBounds.Proofs.BookRamsey611.TriangleColorRangeCuts

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

set_option maxHeartbeats 1500000 in
def rangeTriangleCertificates01_1 : PrunedTriangleCertificate :=
  { rounds := 2
    certificate :=
      { histogram := [0, 0, 0, 2, 8, 0, 0, 0, 0, 25]
        vertex := [(-1, -148197627760)]
        degree := [((0, 0, (1, false)), 9450056000),
          ((0, 2, (-1, false)), -322037184),
          ((0, 2, (-1, true)), -3548206704),
          ((0, 2, (0, false)), -644074368),
          ((0, 2, (0, true)), -1196245680),
          ((0, 2, (1, true)), -1041887504),
          ((0, 4, (-1, true)), -2506319200),
          ((1, 5, (0, true)), 6615039200),
          ((1, 5, (1, true)), 1125776400),
          ((1, 7, (0, true)), 6375811715),
          ((1, 9, (0, true)), 6164728640),
          ((1, 9, (1, true)), -225155280)]
        deficit := [((-1, 5), -358463280),
          ((0, 2), 322037184),
          ((0, 4), -719850320),
          ((1, 5), -225155280)]
        oddRed := [((-1, 5), 3584632800),
          ((1, 9), 225155280)]
        wedge := [((-1, (1, false), (1, false)), 4585920320),
          ((-1, (1, false), (1, true)), 6111668560),
          ((-1, (1, true), (1, true)), 4276483840),
          ((0, (-1, false), (-1, false)), -716926560),
          ((0, (-1, false), (1, false)), -4807202400),
          ((0, (-1, true), (1, true)), 9203532800),
          ((0, (1, false), (1, false)), 11263762400),
          ((0, (1, true), (1, true)), -9373751200),
          ((1, (-1, false), (-1, false)), -14865348960),
          ((1, (-1, false), (-1, true)), -5752208000),
          ((1, (-1, false), (0, false)), -2625472080),
          ((1, (-1, false), (0, true)), -945005600),
          ((1, (-1, false), (1, false)), -9725634640),
          ((1, (-1, false), (1, true)), -15591885219),
          ((1, (-1, true), (0, false)), -945005600),
          ((1, (-1, true), (1, false)), -2138241920),
          ((1, (-1, true), (1, true)), 17738743859),
          ((1, (0, false), (0, true)), -945005600),
          ((1, (0, false), (1, false)), -5631881200),
          ((1, (0, false), (1, true)), -19492574704),
          ((1, (0, true), (1, false)), 4686875600),
          ((1, (0, true), (1, true)), 18547569104)]
        page := [((-1, -1, true, false), 716926560),
          ((-1, 1, false, false), 7432674480),
          ((-1, 1, false, true), -8258527200),
          ((-1, 1, true, false), 5752208000),
          ((-1, 1, true, true), -9203532800),
          ((0, 1, false, true), 945005600),
          ((0, 1, true, false), 945005600)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rangeTriangleCertificates01_1_checked : prunedTriangleCertificateOK rangePrunedTriangleStateTable rangeTriangleCertificates01_1 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def rangeTriangleCertificates01_2 : PrunedTriangleCertificate :=
  { rounds := 2
    certificate :=
      { histogram := [0, 0, 1, 2, 8, 0, 0, 0, 0, 24]
        vertex := [(1, -363091062560634240)]
        degree := [((-1, 1, (0, true)), -61627401740800),
          ((-1, 3, (1, true)), 1861147532572160),
          ((0, 0, (-2, true)), 202839117937814400),
          ((0, 0, (-1, true)), 94774372043403360),
          ((0, 2, (-1, true)), 94774372043403360),
          ((0, 2, (0, false)), -24229487173473120),
          ((0, 2, (0, true)), -53377876835270400),
          ((0, 2, (1, true)), -6587835604576800),
          ((0, 4, (0, false)), -50476942275335520),
          ((0, 4, (0, true)), -103110619274742240),
          ((0, 4, (1, true)), -6587835604576800),
          ((0, 6, (0, false)), -94288118934713760),
          ((0, 6, (0, true)), -141364035892699200),
          ((0, 6, (1, true)), -6587835604576800),
          ((1, 3, (-1, true)), 19906871114071200),
          ((1, 3, (0, true)), 6587835604576800),
          ((1, 7, (0, true)), -4817044152992736),
          ((1, 9, (0, true)), -15050521428052320)]
        deficit := []
        oddRed := [((1, 9), 21638357032629120)]
        wedge := [((-1, (-1, true), (0, false)), -616274017408000),
          ((-1, (1, false), (1, false)), 8372522722214400),
          ((-1, (1, false), (1, true)), -3750467591654400),
          ((-1, (1, true), (1, true)), 3169409232384000),
          ((0, (-2, false), (-1, false)), -105457099294018080),
          ((0, (-2, false), (-1, true)), -34463408015783040),
          ((0, (-2, false), (0, false)), -70993691278235040),
          ((0, (-2, true), (-1, false)), -70993691278235040),
          ((0, (-2, true), (0, true)), 101419558968907200),
          ((0, (-2, true), (1, false)), 33962667947531715),
          ((0, (-1, false), (-1, false)), -68926816031566080),
          ((0, (-1, false), (-1, true)), -47318486319367200),
          ((0, (-1, false), (0, false)), -34463408015783040),
          ((0, (-1, false), (1, false)), -9521433568953600),
          ((0, (-1, false), (1, true)), 43079260019728800),
          ((0, (-1, true), (0, true)), 43079260019728800),
          ((0, (-1, true), (1, false)), 24441234378578115),
          ((0, (-1, true), (1, true)), 54332179507240320),
          ((0, (0, true), (1, false)), 33962667947531715),
          ((0, (1, false), (1, true)), -23238692648361645),
          ((0, (1, true), (1, true)), -114402721191786720),
          ((1, (-2, false), (-1, true)), -9521433568953600),
          ((1, (-2, false), (0, false)), -104956359225766755),
          ((1, (-2, false), (1, true)), -21638357032629120),
          ((1, (-2, true), (0, true)), 36071367124311456),
          ((1, (-2, true), (1, true)), 21638357032629120),
          ((1, (-1, false), (-1, true)), -9521433568953600),
          ((1, (-1, false), (0, false)), -58904642394361155),
          ((1, (-1, false), (0, true)), -54332179507240320),
          ((1, (-1, false), (1, false)), -4186261361107200),
          ((1, (-1, false), (1, true)), -25824618393736320),
          ((1, (-1, true), (1, false)), -1584704616192000),
          ((1, (-1, true), (1, true)), 29575085985390720),
          ((1, (0, false), (0, false)), -67925335895063430),
          ((1, (0, false), (1, false)), -33962667947531715),
          ((1, (0, false), (1, true)), -454172762301295296),
          ((1, (0, true), (1, false)), 57201360595893360),
          ((1, (0, true), (1, true)), 511374122897188656),
          ((1, (1, false), (1, true)), -21638357032629120),
          ((1, (1, true), (1, true)), 43276714065258240)]
        page := [((-2, 0, false, false), 70993691278235040),
          ((-2, 0, false, true), -101419558968907200),
          ((-2, 0, true, false), 70993691278235040),
          ((-2, 0, true, true), -101419558968907200),
          ((-1, 0, false, false), 34463408015783040),
          ((-1, 0, false, true), -43079260019728800),
          ((-1, 0, true, false), 34463408015783040),
          ((-1, 0, true, true), -43079260019728800),
          ((-1, 1, true, false), 9521433568953600),
          ((-1, 1, true, true), -11252919487511520),
          ((0, 1, false, false), 33962667947531715),
          ((0, 1, false, true), -33962667947531715),
          ((1, 1, true, false), 43276714065258240)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rangeTriangleCertificates01_2_checked : prunedTriangleCertificateOK rangePrunedTriangleStateTable rangeTriangleCertificates01_2 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def rangeTriangleCertificates01_3 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 7, 9, 0, 0, 0, 0, 19]
        vertex := [(1, -82592584569991860)]
        degree := [((-1, 1, (0, true)), 6559024647848400),
          ((-1, 3, (0, true)), 3493377090321300),
          ((-1, 3, (1, true)), -6401710598070060),
          ((-1, 7, (-1, true)), -6094567174173660),
          ((-1, 7, (1, true)), -2141958837010356),
          ((-1, 9, (-1, false)), 28464787685880),
          ((0, 0, (0, false)), 1280915445864600),
          ((0, 2, (-1, true)), -3065647557527100),
          ((0, 2, (0, true)), -3505165155601200),
          ((0, 2, (1, true)), -1581657217210980),
          ((0, 4, (-1, true)), -3065647557527100),
          ((0, 4, (1, true)), -2998372867884810),
          ((0, 6, (-1, true)), -3530105031201840),
          ((0, 6, (1, true)), -2998372867884810),
          ((0, 8, (-1, true)), -3322274683809510),
          ((0, 8, (1, true)), -2998372867884810),
          ((1, 1, (0, true)), 3856798083824010),
          ((1, 3, (0, true)), 2440082433150180),
          ((1, 5, (0, true)), 858425215939200),
          ((1, 7, (0, true)), -920936381766570),
          ((1, 9, (0, true)), -2943626447773620)]
        deficit := [((-1, 3), -18976525123920),
          ((-1, 5), -22771830148704),
          ((-1, 7), -24398389445040),
          ((-1, 9), -28464787685880),
          ((0, 8), -207830347392330)]
        oddRed := [((-1, 7), 6118965563618700),
          ((-1, 9), 28464787685880),
          ((1, 1), 36145304204490)]
        wedge := [((-1, (-1, false), (-1, false)), 113859150743520),
          ((-1, (-1, false), (-1, true)), -85394363057640),
          ((-1, (-1, false), (1, false)), 56929575371760),
          ((-1, (-1, false), (1, true)), -6644610137310600),
          ((-1, (0, false), (1, true)), -299744923778300),
          ((-1, (0, true), (1, false)), -6416027182747000),
          ((-1, (1, false), (1, false)), 23930429013621130),
          ((-1, (1, false), (1, true)), 5377533944871725),
          ((0, (-1, false), (-1, false)), -215502621057360),
          ((0, (-1, false), (-1, true)), -292772430486900),
          ((0, (-1, false), (0, false)), -292772430486900),
          ((0, (-1, false), (0, true)), -107303151992400),
          ((0, (-1, true), (-1, true)), -343370086375680),
          ((0, (-1, true), (1, false)), 6287935638160540),
          ((0, (-1, true), (1, true)), 6416027182747000),
          ((0, (0, false), (0, false)), -256183089172920),
          ((0, (1, false), (1, false)), 3724562582724620),
          ((0, (1, false), (1, true)), -3427432681988770),
          ((0, (1, true), (1, true)), -10579427946702160),
          ((1, (-1, false), (0, false)), -164680885900440),
          ((1, (-1, false), (1, false)), -11965214506810565),
          ((1, (-1, false), (1, true)), -11965214506810565),
          ((1, (-1, true), (-1, true)), 13118431548505920),
          ((1, (-1, true), (0, false)), -6287935638160540),
          ((1, (-1, true), (0, true)), 505596031153850),
          ((1, (-1, true), (1, true)), 6587680561938840),
          ((1, (0, false), (0, false)), -256183089172920),
          ((1, (0, false), (1, false)), -1862281291362310),
          ((1, (0, false), (1, true)), -11696290220101900),
          ((1, (0, true), (1, false)), 5289713973351080),
          ((1, (0, true), (1, true)), 15123722902090670)]
        page := [((-1, -1, false, false), -113859150743520),
          ((-1, -1, false, true), 170788726115280),
          ((-1, 0, false, false), 164680885900440),
          ((-1, 0, false, true), -205851107375550),
          ((-1, 0, true, false), 292772430486900),
          ((-1, 0, true, true), 171685043187840),
          ((-1, 1, true, false), 6587680561938840),
          ((-1, 1, true, true), -10540288899102144),
          ((0, 0, false, false), 256183089172920),
          ((0, 0, true, false), 214606303984800),
          ((0, 0, true, true), -343370086375680),
          ((0, 1, true, true), 171685043187840)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rangeTriangleCertificates01_3_checked : prunedTriangleCertificateOK rangePrunedTriangleStateTable rangeTriangleCertificates01_3 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def rangeTriangleCertificates01_4 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 7, 3, 0, 0, 0, 0, 25]
        vertex := [(1, -27643980)]
        degree := [((-1, 1, (-1, false)), -8091720),
          ((-1, 1, (0, true)), 1468740),
          ((-1, 1, (1, true)), -29857590),
          ((-1, 3, (-1, false)), -8091720),
          ((-1, 3, (1, true)), -39887610),
          ((-1, 5, (-1, false)), -8091720),
          ((-1, 5, (1, true)), -39887610),
          ((-1, 7, (-1, false)), -8091720),
          ((-1, 7, (1, true)), -39887610),
          ((-1, 9, (-1, false)), -8091720),
          ((-1, 9, (1, true)), -39887610),
          ((-1, 11, (-1, false)), -8091720),
          ((-1, 11, (1, true)), -39887610),
          ((0, 2, (-1, true)), -1468740),
          ((0, 2, (0, false)), -806910),
          ((0, 2, (1, true)), -6764940),
          ((0, 4, (-1, true)), -1468740),
          ((0, 4, (0, false)), -2675140),
          ((0, 4, (1, true)), -8989110),
          ((0, 6, (-1, true)), -1468740),
          ((0, 6, (1, true)), -8989110),
          ((0, 8, (-1, true)), -1468740),
          ((0, 8, (1, true)), -8989110),
          ((0, 10, (-1, true)), -1468740),
          ((0, 10, (1, true)), -8989110),
          ((0, 12, (-1, true)), -1468740),
          ((0, 12, (1, true)), -8989110),
          ((1, 1, (-1, false)), -32294850),
          ((1, 1, (0, true)), 8989110),
          ((1, 3, (-1, false)), -32294850),
          ((1, 3, (0, true)), 6764940),
          ((1, 5, (-1, false)), -32294850),
          ((1, 5, (-1, true)), 10030020),
          ((1, 5, (0, false)), -296790),
          ((1, 5, (1, false)), -296790),
          ((1, 5, (1, true)), -296790),
          ((1, 7, (-1, false)), -32294850),
          ((1, 9, (-1, false)), -32294850),
          ((1, 9, (0, true)), -6311760),
          ((1, 9, (1, true)), -13076700)]
        deficit := [((1, 5), 59358)]
        oddRed := [((1, 9), 13076700)]
        wedge := [((-1, (-1, false), (-1, false)), -4045860),
          ((-1, (-1, false), (1, false)), 3005660),
          ((-1, (-1, false), (1, true)), 1869070),
          ((-1, (-1, true), (-1, true)), 8091720),
          ((-1, (-1, true), (1, false)), -1869070),
          ((-1, (-1, true), (1, true)), 41020),
          ((-1, (0, false), (1, false)), 939890),
          ((-1, (0, false), (1, true)), 939890),
          ((0, (-1, false), (-1, false)), -4045860),
          ((0, (-1, false), (1, false)), 3934840),
          ((0, (-1, false), (1, true)), -939890),
          ((0, (-1, true), (-1, true)), 8091720),
          ((0, (-1, true), (1, true)), -1828050),
          ((0, (1, false), (1, true)), 687015),
          ((0, (1, true), (1, true)), 1374030),
          ((1, (-1, false), (-1, false)), -307720),
          ((1, (-1, false), (1, false)), 4874730),
          ((1, (-1, true), (-1, true)), 4353580),
          ((1, (-1, true), (1, true)), -1828050),
          ((1, (0, false), (1, true)), -5516940),
          ((1, (0, true), (1, false)), -687015),
          ((1, (0, true), (1, true)), 4829925)]
        page := [((-1, -1, false, false), 4045860),
          ((-1, -1, false, true), -8091720),
          ((-1, -1, true, false), 4045860),
          ((-1, -1, true, true), -8091720),
          ((-1, 1, false, false), -4874730),
          ((-1, 1, false, true), 1828050),
          ((-1, 1, true, false), -4874730),
          ((-1, 1, true, true), 1828050)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rangeTriangleCertificates01_4_checked : prunedTriangleCertificateOK rangePrunedTriangleStateTable rangeTriangleCertificates01_4 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

def rangeTriangleCertificates01 : List PrunedTriangleCertificate :=
  [rangeTriangleCertificates01_1, rangeTriangleCertificates01_2, rangeTriangleCertificates01_3, rangeTriangleCertificates01_4]

theorem rangeTriangleCertificates01_checked : rangeTriangleCertificates01.all (prunedTriangleCertificateOK rangePrunedTriangleStateTable) = true := by
  simp only [rangeTriangleCertificates01, List.all_cons, List.all_nil, rangeTriangleCertificates01_1_checked, rangeTriangleCertificates01_2_checked, rangeTriangleCertificates01_3_checked, rangeTriangleCertificates01_4_checked, Bool.and_self]

#print axioms rangeTriangleCertificates01_checked

end LeapsInBounds.Proofs.BookRamsey611
