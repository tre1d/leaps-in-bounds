module

public import LeapsInBounds.Proofs.BookRamsey611.TrianglePrunedCertificate
public import LeapsInBounds.Proofs.BookRamsey611.TriangleStateCuts

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates02_1 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 1, 5, 0, 0, 0, 0, 29]
        vertex := [(-1, 926317600),
          (1, -211048552)]
        degree := [((-1, 3, (1, true)), -69059148),
          ((-1, 5, (1, false)), -4201275),
          ((-1, 5, (1, true)), -69059148),
          ((-1, 7, (1, true)), -69059148),
          ((0, 0, (1, true)), -28905432),
          ((0, 2, (1, true)), -36910312),
          ((0, 4, (-1, false)), -270400),
          ((0, 4, (-1, true)), -135200),
          ((0, 4, (0, false)), -540800),
          ((0, 4, (0, true)), -540800),
          ((0, 4, (1, true)), -36910312),
          ((0, 6, (0, false)), -1716780),
          ((0, 6, (1, true)), -36910312),
          ((0, 8, (0, true)), -1489228),
          ((0, 8, (1, true)), -36910312),
          ((1, 3, (0, false)), -45713200),
          ((1, 3, (0, true)), 8004880),
          ((1, 5, (0, false)), -45713200),
          ((1, 5, (1, true)), -53928272)]
        deficit := [((-1, 7), -67600),
          ((0, 4), 135200)]
        oddRed := [((1, 3), 4571320),
          ((1, 5), 12441000)]
        wedge := [((-1, (0, false), (0, true)), 214195),
          ((-1, (0, true), (0, true)), 428390),
          ((-1, (0, true), (1, false)), -13544084),
          ((-1, (1, false), (1, true)), -41487272),
          ((-1, (1, true), (1, true)), -89023376),
          ((0, (-1, false), (1, false)), 3024416),
          ((0, (-1, true), (0, false)), -214195),
          ((0, (-1, true), (0, true)), -214195),
          ((0, (-1, true), (1, false)), 1546904),
          ((0, (-1, true), (1, true)), 10519668),
          ((0, (0, false), (1, false)), 3024416),
          ((0, (0, true), (1, true)), 1546904),
          ((0, (1, false), (1, false)), -17598568),
          ((0, (1, false), (1, true)), -8799284),
          ((1, (-1, false), (0, true)), 3024416),
          ((1, (-1, false), (1, true)), 41487272),
          ((1, (-1, true), (1, false)), 44511688),
          ((1, (0, false), (1, false)), 11823700),
          ((1, (0, false), (1, true)), 10346188)]
        page := [((-1, 1, true, false), -3024416),
          ((-1, 1, true, true), -8972764),
          ((0, 1, false, false), -3024416),
          ((0, 1, false, true), -1546904),
          ((0, 1, true, false), -3024416),
          ((0, 1, true, true), -1546904),
          ((1, 1, true, false), -82974544)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates02_1_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates02_1 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates02_2 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 1, 7, 0, 0, 0, 0, 27]
        vertex := [(1, -84459425100)]
        degree := [((-1, 1, (0, true)), 9556349250),
          ((-1, 5, (0, false)), -3922181685),
          ((0, 0, (-1, false)), -23140627440),
          ((0, 0, (-1, true)), 9556349250),
          ((0, 2, (-1, false)), -23140627440),
          ((0, 2, (0, false)), -6811733852),
          ((0, 4, (-1, false)), -23140627440),
          ((0, 4, (0, false)), -1499601600),
          ((0, 4, (0, true)), -11531524935),
          ((0, 4, (1, true)), -374900400),
          ((0, 6, (-1, false)), -23140627440),
          ((0, 6, (0, true)), -12377622390),
          ((0, 8, (-1, false)), -23140627440),
          ((0, 10, (-1, false)), -23140627440),
          ((1, 5, (-1, false)), -650529879300),
          ((1, 5, (-1, true)), -503083731780),
          ((1, 5, (1, false)), 302007989745),
          ((1, 5, (1, true)), 109821087180),
          ((1, 7, (-1, false)), -650529879300),
          ((1, 7, (-1, true)), -503083731780),
          ((1, 7, (0, true)), -3999769116),
          ((1, 7, (1, false)), 302007989745),
          ((1, 7, (1, true)), 105821318064)]
        deficit := [((-1, 1), 4701245430),
          ((0, 4), 374900400),
          ((1, 5), -27455271795),
          ((1, 7), -27455271795)]
        oddRed := [((-1, 7), 14257594680),
          ((1, 5), 27455271795),
          ((1, 7), 31455040911)]
        wedge := [((-1, (0, false), (1, true)), -5780057220),
          ((-1, (1, false), (1, true)), 21675214575),
          ((0, (-1, false), (0, false)), -8734269600),
          ((0, (-1, true), (0, true)), 13810415430),
          ((0, (-1, true), (1, false)), -65052987930),
          ((0, (1, false), (1, false)), 11819746860),
          ((0, (1, false), (1, true)), 21264287665),
          ((0, (1, true), (1, true)), -24201715120),
          ((1, (-1, false), (0, false)), 56318718330),
          ((1, (-1, false), (1, false)), 65052987930),
          ((1, (-1, false), (1, true)), -60583121175),
          ((1, (-1, true), (0, false)), 65052987930),
          ((1, (-1, true), (0, true)), 19590472650),
          ((1, (-1, true), (1, false)), -27455271795),
          ((1, (-1, true), (1, true)), 38907906600),
          ((1, (0, false), (1, false)), -5909873430),
          ((1, (0, false), (1, true)), -21264287665),
          ((1, (0, true), (1, false)), -15354414235),
          ((1, (1, false), (1, true)), -27455271795)]
        page := [((-1, 0, false, false), 8734269600),
          ((-1, 0, false, true), -13810415430),
          ((-1, 0, true, false), 8734269600),
          ((-1, 0, true, true), -13810415430),
          ((-1, 1, false, false), -65052987930),
          ((-1, 1, true, false), -59272930710),
          ((-1, 1, true, true), -5780057220),
          ((1, 1, false, true), 54910543590)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates02_2_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates02_2 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates02_3 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 3, 3, 0, 0, 0, 0, 29]
        vertex := [(0, -177343637172),
          (1, -164535980764)]
        degree := [((-1, 5, (1, true)), -1498575845225),
          ((-1, 7, (1, true)), -5971450312354),
          ((0, 0, (-1, false)), 22171654028),
          ((0, 0, (0, false)), 10665515672),
          ((0, 0, (0, true)), 6253372020),
          ((0, 2, (-1, false)), 22171654028),
          ((0, 2, (0, false)), 10581933935),
          ((0, 2, (0, true)), 6253372020),
          ((0, 4, (-1, false)), 22171654028),
          ((0, 4, (0, false)), 10665515672),
          ((0, 4, (0, true)), 6253372020),
          ((0, 6, (-1, false)), 18419630816),
          ((0, 6, (-1, true)), -2501348808),
          ((0, 8, (-1, false)), 22171654028),
          ((0, 8, (0, false)), -37024370136),
          ((0, 8, (0, true)), 6253372020),
          ((1, 1, (-1, false)), 10853282324),
          ((1, 1, (-1, true)), 6015419031244),
          ((1, 1, (0, true)), 2071855016),
          ((1, 3, (-1, true)), 1542544564115),
          ((1, 3, (0, true)), 2071855016),
          ((1, 5, (-1, true)), 43968718890),
          ((1, 5, (0, true)), 2071855016),
          ((1, 5, (1, true)), -633277078)]
        deficit := [((-1, 3), -3286572530),
          ((-1, 5), -3286572530),
          ((-1, 7), -3286572530),
          ((0, 2), -1170144318),
          ((0, 4), -1170144318),
          ((0, 6), 80530086),
          ((0, 8), -1170144318),
          ((1, 1), -5507171248),
          ((1, 3), -80530086),
          ((1, 5), -80530086)]
        oddRed := []
        wedge := [((-1, (-1, false), (-1, false)), -160977420852),
          ((-1, (-1, false), (-1, true)), -35783758512),
          ((-1, (-1, false), (0, true)), -222517324968),
          ((-1, (-1, false), (1, false)), 300835349554),
          ((-1, (-1, true), (-1, true)), 71567517024),
          ((-1, (-1, true), (1, true)), 223751194098),
          ((-1, (0, false), (1, true)), -69460555996),
          ((-1, (1, false), (1, false)), 1680448263386),
          ((-1, (1, false), (1, true)), 771933720015),
          ((0, (-1, false), (-1, false)), -232544937876),
          ((0, (-1, false), (-1, true)), -11197757226),
          ((0, (-1, false), (0, false)), 6606823568),
          ((0, (-1, false), (0, true)), -134216810),
          ((0, (-1, false), (1, false)), 69460555996),
          ((0, (-1, false), (1, true)), 58262798770),
          ((0, (-1, true), (-1, true)), 445034649936),
          ((0, (-1, true), (0, false)), -1035927508),
          ((0, (-1, true), (0, true)), -11063540416),
          ((0, (-1, true), (1, false)), -134216810),
          ((0, (-1, true), (1, true)), -17785429178),
          ((0, (0, false), (0, false)), -268433620),
          ((0, (0, false), (1, true)), -1035927508),
          ((0, (0, true), (0, true)), -2071855016),
          ((0, (0, true), (1, false)), -134216810),
          ((0, (1, false), (1, true)), -1170144318),
          ((1, (-1, false), (-1, false)), -465089875752),
          ((1, (-1, false), (-1, true)), -300835349554),
          ((1, (-1, false), (0, false)), 5705112870),
          ((1, (-1, false), (0, true)), -59298726278),
          ((1, (-1, false), (1, false)), -771933720015),
          ((1, (-1, false), (1, true)), -849017875471),
          ((1, (0, false), (1, false)), 134216810),
          ((1, (0, false), (1, true)), 1035927508)]
        page := [((-1, -1, true, false), 232544937876),
          ((-1, -1, true, true), -465089875752),
          ((-1, 0, false, false), -6741040378),
          ((-1, 0, false, true), 11197757226),
          ((-1, 0, true, false), -5570896060),
          ((-1, 0, true, true), 10027612908),
          ((-1, 1, false, false), -68290411678),
          ((-1, 1, false, true), 77084155456),
          ((-1, 1, true, true), 8793743778),
          ((0, 0, false, false), 268433620),
          ((0, 0, false, true), 2071855016),
          ((0, 0, true, false), 268433620),
          ((0, 0, true, true), 2071855016),
          ((0, 1, false, false), -134216810),
          ((0, 1, false, true), 134216810),
          ((0, 1, true, false), 1035927508),
          ((0, 1, true, true), -1035927508),
          ((1, 1, true, false), -2071855016)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates02_3_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates02_3 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def prunedTriangleCertificates02_4 : PrunedTriangleCertificate :=
  { rounds := 1
    certificate :=
      { histogram := [0, 0, 0, 2, 6, 0, 0, 0, 0, 27]
        vertex := [(1, -12459712950)]
        degree := [((-1, 1, (-1, false)), -12608932140),
          ((-1, 1, (-1, true)), -903579750),
          ((-1, 1, (1, true)), -10559140500),
          ((-1, 3, (-1, false)), -12608932140),
          ((-1, 3, (-1, true)), -92406330),
          ((-1, 3, (0, true)), 1535239440),
          ((-1, 3, (1, true)), -27209241510),
          ((-1, 5, (-1, false)), -12608932140),
          ((-1, 5, (0, true)), 1535239440),
          ((-1, 5, (1, true)), -27209241510),
          ((-1, 7, (-1, false)), -12608932140),
          ((-1, 7, (0, true)), 903579750),
          ((-1, 7, (1, true)), -27209241510),
          ((-1, 9, (-1, false)), -12608932140),
          ((-1, 9, (-1, true)), -816472350),
          ((-1, 9, (0, true)), 1535239440),
          ((-1, 9, (1, true)), -50799103710),
          ((0, 0, (-1, true)), 1354061700),
          ((0, 0, (1, true)), 4910298300),
          ((0, 2, (-1, true)), 1354061700),
          ((0, 2, (0, false)), -848604625),
          ((0, 4, (-1, true)), 1354061700),
          ((0, 4, (1, true)), -20528728260),
          ((0, 6, (-1, true)), 1354061700),
          ((0, 6, (1, true)), -20528728260),
          ((0, 8, (-1, true)), 1354061700),
          ((0, 8, (1, true)), -20528728260),
          ((0, 10, (-1, true)), 1354061700),
          ((0, 10, (1, true)), -20528728260),
          ((1, 3, (-1, true)), 16650101010),
          ((1, 3, (1, false)), 72843388200),
          ((1, 5, (-1, true)), 16650101010),
          ((1, 5, (0, true)), -4910298300),
          ((1, 5, (1, false)), 72843388200),
          ((1, 5, (1, true)), 3698328720),
          ((1, 7, (0, true)), -4910298300),
          ((1, 7, (1, false)), 72843388200),
          ((1, 7, (1, true)), 24227056980)]
        deficit := [((-1, 1), 262663740),
          ((-1, 3), 262663740),
          ((-1, 7), -99369270),
          ((-1, 9), 262663740),
          ((1, 3), -7284338820),
          ((1, 5), -7284338820),
          ((1, 7), -7284338820)]
        oddRed := [((-1, 1), 1535239440),
          ((-1, 7), 993692700),
          ((1, 5), 32723365380),
          ((1, 7), 12194637120)]
        wedge := [((-1, (-1, true), (0, false)), 951285690),
          ((-1, (-1, true), (1, false)), 1801276020),
          ((-1, (-1, true), (1, true)), 310552080),
          ((-1, (1, false), (1, false)), -82858128),
          ((-1, (1, false), (1, true)), 6506557008),
          ((-1, (1, true), (1, true)), -5273996076),
          ((0, (-1, false), (-1, false)), -2101309920),
          ((0, (-1, false), (-1, true)), -1050654960),
          ((0, (-1, false), (0, false)), -1050654960),
          ((0, (-1, false), (1, true)), 1313318700),
          ((0, (-1, true), (-1, true)), 2626637400),
          ((0, (-1, true), (0, true)), 1313318700),
          ((0, (-1, true), (1, true)), 3425146800),
          ((0, (1, false), (1, false)), 2627995500),
          ((0, (1, false), (1, true)), 3367570980),
          ((0, (1, true), (1, true)), -10461531180),
          ((1, (-1, false), (-1, false)), -3801290580),
          ((1, (-1, false), (0, false)), -2951300250),
          ((1, (-1, false), (0, true)), -1313318700),
          ((1, (-1, false), (1, false)), -9143555046),
          ((1, (-1, false), (1, true)), -13001086491),
          ((1, (-1, true), (-1, true)), 3602552040),
          ((1, (-1, true), (1, false)), 2636998038),
          ((1, (-1, true), (1, true)), 8606357583),
          ((1, (0, false), (1, false)), -8598336570),
          ((1, (0, false), (1, true)), -3367570980),
          ((1, (0, true), (1, false)), 5230765590),
          ((1, (1, false), (1, false)), -14568677640)]
        page := [((-1, -1, false, true), -3602552040),
          ((-1, -1, true, false), 198738540),
          ((-1, 0, false, false), 1050654960),
          ((-1, 0, false, true), -1313318700),
          ((-1, 0, true, false), 1050654960),
          ((-1, 0, true, true), -1313318700),
          ((-1, 1, false, false), 1900645290),
          ((-1, 1, false, true), -2111828100),
          ((-1, 1, true, true), -2111828100),
          ((1, 1, false, false), 14568677640)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prunedTriangleCertificates02_4_checked : prunedTriangleCertificateOK prunedTriangleStateTable prunedTriangleCertificates02_4 = true := by
  apply prunedTriangleCertificate_check_parts <;> decide +kernel

def prunedTriangleCertificates02 : List PrunedTriangleCertificate :=
  [prunedTriangleCertificates02_1, prunedTriangleCertificates02_2, prunedTriangleCertificates02_3, prunedTriangleCertificates02_4]

theorem prunedTriangleCertificates02_checked : prunedTriangleCertificates02.all (prunedTriangleCertificateOK prunedTriangleStateTable) = true := by
  simp only [prunedTriangleCertificates02, List.all_cons, List.all_nil, prunedTriangleCertificates02_1_checked, prunedTriangleCertificates02_2_checked, prunedTriangleCertificates02_3_checked, prunedTriangleCertificates02_4_checked, Bool.and_self]

#print axioms prunedTriangleCertificates02_checked

end LeapsInBounds.Proofs.BookRamsey611
