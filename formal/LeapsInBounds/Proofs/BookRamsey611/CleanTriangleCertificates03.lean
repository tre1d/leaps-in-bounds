module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleCleanCertificate
public import LeapsInBounds.Proofs.BookRamsey611.TriangleColorRangeCuts

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates03_1 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 28484183840
    certificate :=
      { histogram := [0, 0, 0, 10, 0, 0, 0, 0, 0, 25]
        vertex := [(-1, -46822958000)]
        degree := [((-1, 1, (-1, false)), 4954195120),
          ((-1, 1, (-1, true)), 4739184800),
          ((-1, 1, (0, false)), 1711847200),
          ((-1, 1, (0, true)), 61066880),
          ((-1, 3, (-1, false)), 3137792560),
          ((-1, 3, (-1, true)), 1941498160),
          ((-1, 3, (0, false)), 1711847200),
          ((-1, 3, (0, true)), -593114480),
          ((-1, 5, (-1, false)), 4954195120),
          ((-1, 5, (-1, true)), 4739184800),
          ((-1, 5, (0, false)), -1262002700),
          ((-1, 7, (-1, false)), -1680663600),
          ((-1, 9, (-1, false)), -1680663600),
          ((-1, 11, (-1, false)), -1680663600),
          ((-1, 11, (0, true)), -15266720),
          ((0, 0, (-1, true)), 3450013840),
          ((0, 0, (0, false)), 2943924480),
          ((0, 2, (-1, true)), 3388946960),
          ((0, 2, (0, false)), 2943924480),
          ((0, 4, (-1, true)), 3388946960),
          ((0, 4, (0, false)), 1025116560),
          ((0, 6, (0, false)), 1635140640),
          ((0, 6, (0, true)), -1090653200),
          ((0, 8, (0, false)), 549777704),
          ((0, 8, (0, true)), -1496341735),
          ((0, 10, (0, true)), -1635513600),
          ((0, 12, (-1, true)), 3388946960)]
        deficit := [((-1, 1), -746504080),
          ((-1, 3), -141036560),
          ((-1, 5), -746504080),
          ((-1, 7), 201332880),
          ((-1, 9), 201332880),
          ((-1, 11), 201332880),
          ((0, 2), -327102720),
          ((0, 4), -327102720),
          ((0, 6), -108972080),
          ((0, 8), -27834373),
          ((0, 12), -327102720)]
        oddRed := [((-1, 3), 981284080)]
        wedge := [((-1, (-1, false), (-1, false)), 180888960),
          ((-1, (-1, false), (-1, true)), -291777360),
          ((-1, (-1, false), (0, true)), -836948560),
          ((-1, (-1, true), (-1, true)), -1090342400),
          ((-1, (0, false), (0, false)), 788860800),
          ((-1, (0, true), (0, true)), -654205440),
          ((0, (-1, false), (-1, false)), -402665760),
          ((0, (-1, false), (-1, true)), 150740800),
          ((0, (-1, false), (0, false)), -686207760),
          ((0, (-1, false), (0, true)), 150740800),
          ((0, (0, false), (0, true)), 545171200),
          ((0, (0, true), (0, true)), -1744547840)]
        page := [((-1, -1, false, false), -180888960),
          ((-1, -1, false, true), 1673897120),
          ((-1, -1, true, false), 402665760),
          ((-1, -1, true, true), 1090342400),
          ((-1, 0, false, false), 291777360),
          ((-1, 0, false, true), -150740800),
          ((-1, 0, true, false), 686207760),
          ((-1, 0, true, true), -545171200),
          ((0, 0, false, true), 654205440),
          ((0, 0, true, false), -1090342400),
          ((0, 0, true, true), 1744547840)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates03_1_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates03_1 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates03_2 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 114364101303504
    certificate :=
      { histogram := [0, 0, 1, 4, 0, 0, 0, 0, 0, 30]
        vertex := [(-2, 484442990252496),
          (0, -83022823250688)]
        degree := [((-2, 2, (0, true)), -5722998275088),
          ((-2, 4, (-1, false)), -67554327460284),
          ((-2, 4, (0, false)), -3535721664372),
          ((-2, 4, (0, true)), -5722998275088),
          ((-1, 1, (-2, false)), 336967505400600),
          ((-1, 1, (-1, true)), -11448507291480),
          ((-1, 1, (0, true)), 9936276758160),
          ((-1, 3, (-2, false)), 270683652405420),
          ((-1, 3, (-1, true)), -11448507291480),
          ((-1, 3, (0, true)), 5285379230376),
          ((-1, 5, (-2, false)), 270683652405420),
          ((-1, 5, (-2, true)), -63994151536884),
          ((-1, 5, (-1, true)), -11448507291480),
          ((-1, 5, (0, true)), 5285379230376),
          ((-1, 7, (-2, false)), 204399799410240),
          ((-1, 7, (-2, true)), -63994151536884),
          ((-1, 7, (-1, true)), -11448507291480),
          ((-1, 7, (0, true)), 5285379230376),
          ((0, 0, (-2, false)), 5722998275088),
          ((0, 0, (-2, true)), 44592020866848),
          ((0, 0, (-1, true)), 4650897527784),
          ((0, 2, (-2, false)), 3535721664372),
          ((0, 2, (-2, true)), 44592020866848),
          ((0, 4, (-2, true)), 38869022591760),
          ((0, 4, (0, false)), -3516274470195),
          ((0, 6, (-2, true)), 38869022591760),
          ((0, 6, (0, false)), -7075425606336),
          ((0, 8, (-2, false)), -2187276610716),
          ((0, 8, (-2, true)), 38869022591760),
          ((0, 8, (0, false)), -10352362948816)]
        deficit := [((-2, 2), 10122602095080),
          ((-2, 4), 10122602095080),
          ((-1, 1), 1270474465104)]
        oddRed := [((-1, 3), 2289701458296),
          ((-1, 5), 2289701458296),
          ((-1, 7), 2289701458296)]
        wedge := [((-2, (-1, false), (0, false)), -20611959547428),
          ((-2, (-1, false), (0, true)), 13489682661972),
          ((-2, (-1, true), (-1, true)), -66164830432416),
          ((-1, (-2, false), (-1, false)), -5342636736024),
          ((-1, (-2, false), (0, true)), -33214881828),
          ((-1, (-2, true), (-1, false)), 40714753410528),
          ((-1, (-2, true), (-1, true)), -56161250900100),
          ((-1, (-2, true), (0, false)), 32015463325836),
          ((-1, (-1, false), (-1, false)), -10685273472048),
          ((-1, (-1, false), (-1, true)), 5342636736024),
          ((-1, (-1, false), (0, false)), -10424534596440),
          ((-1, (-1, true), (-1, true)), 2441762071308),
          ((-1, (0, false), (0, false)), -2019471178992),
          ((0, (-2, false), (-1, false)), 3356653348668),
          ((0, (-2, false), (-1, true)), 16573012158336),
          ((0, (-2, false), (0, false)), -12173408338344),
          ((0, (-2, true), (-1, false)), -25663091000316),
          ((0, (-2, true), (-1, true)), -69617718680244),
          ((0, (-2, true), (0, true)), 16573012158336),
          ((0, (-1, false), (-1, true)), 6352372325520),
          ((0, (-1, false), (0, false)), -4072162270920),
          ((0, (-1, false), (0, true)), 1009735589496),
          ((0, (-1, true), (-1, true)), 15264676388640),
          ((0, (-1, true), (0, true)), 5342636736024)]
        page := [((-2, -1, false, true), 56161250900100),
          ((-2, -1, true, false), -35372116674504),
          ((-2, -1, true, true), 91533367574604),
          ((-2, 0, false, false), 12173408338344),
          ((-2, 0, false, true), -16573012158336),
          ((-2, 0, true, false), 12173408338344),
          ((-2, 0, true, true), -16573012158336),
          ((-1, -1, false, false), 10685273472048),
          ((-1, -1, false, true), -15264676388640),
          ((-1, -1, true, true), -4579402916592),
          ((-1, 0, false, false), 5081897860416),
          ((-1, 0, false, true), -6352372325520),
          ((-1, 0, true, false), 4072162270920),
          ((-1, 0, true, true), -5342636736024)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates03_2_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates03_2 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

set_option maxHeartbeats 1500000 in
def cleanTriangleCertificates03_3 : CleanTriangleCertificate :=
  { rounds := 0
    cleanMax := 12
    cleanWeight := 2315079509718409968
    certificate :=
      { histogram := [0, 0, 1, 6, 0, 0, 0, 0, 0, 28]
        vertex := [(-2, -5148137190967684032),
          (0, -1367989531782165888)]
        degree := [((-2, 0, (0, false)), 23487146444588832),
          ((-2, 0, (0, true)), 77460405902465232),
          ((-2, 4, (-1, false)), -274622200865863968),
          ((-2, 6, (-1, false)), -47684805716756640),
          ((-1, 1, (-2, true)), 218697219065028144),
          ((-1, 1, (-1, true)), 534363479537190960),
          ((-1, 1, (0, false)), 3161495144150496),
          ((-1, 1, (0, true)), 245593170283305792),
          ((-1, 3, (-2, false)), -226937395149107328),
          ((-1, 3, (-2, true)), 293277976000062432),
          ((-1, 3, (-1, true)), 534363479537190960),
          ((-1, 5, (-2, false)), -226937395149107328),
          ((-1, 7, (-2, false)), -468193834034252784),
          ((-1, 9, (-2, false)), -453874790298214656),
          ((-1, 9, (-2, true)), -264639888527986176),
          ((0, 0, (-2, false)), -775773891003538464),
          ((0, 0, (-1, true)), 272489121501583440),
          ((0, 0, (0, false)), 485759335120887600),
          ((0, 0, (0, true)), 269866297289382000),
          ((0, 2, (-2, false)), -775773891003538464),
          ((0, 2, (-2, true)), 12568318002079920),
          ((0, 2, (-1, true)), 26895951218277648),
          ((0, 2, (0, false)), 485759335120887600),
          ((0, 2, (0, true)), 269866297289382000),
          ((0, 4, (-2, false)), -775773891003538464),
          ((0, 4, (-2, true)), -64892087900385312),
          ((0, 4, (0, false)), 319742326056981776),
          ((0, 4, (0, true)), 269866297289382000),
          ((0, 6, (-2, false)), -775773891003538464),
          ((0, 6, (-2, true)), -64892087900385312),
          ((0, 6, (0, false)), 160005484260109791),
          ((0, 6, (0, true)), 269866297289382000),
          ((0, 8, (-2, false)), -799261037448127296),
          ((0, 8, (-2, true)), -64892087900385312),
          ((0, 8, (0, false)), 13161268938384528),
          ((0, 8, (0, true)), 269866297289382000),
          ((0, 10, (-2, false)), -907207556363880096),
          ((0, 10, (-2, true)), -64892087900385312),
          ((0, 10, (-1, false)), -53973259457876400),
          ((0, 10, (-1, true)), -53973259457876400)]
        deficit := [((-2, 2), 226937395149107328),
          ((-2, 4), 226937395149107328),
          ((-1, 1), 47684805716756640),
          ((-1, 7), 7159521868019064),
          ((0, 2), -53973259457876400),
          ((0, 4), -53973259457876400),
          ((0, 6), -53973259457876400),
          ((0, 8), -53973259457876400)]
        oddRed := [((-1, 1), 26895951218277648),
          ((-1, 7), 286118454132043368)]
        wedge := [((-2, (-1, false), (-1, false)), -409414036764639360),
          ((-2, (-1, false), (0, false)), 63850633562383152),
          ((-2, (-1, true), (-1, true)), 228470876402782784),
          ((-2, (-1, true), (0, true)), 35855709269290464),
          ((-1, (-2, false), (-1, false)), -23573067392403792),
          ((-1, (-2, false), (0, true)), -124112346761379312),
          ((-1, (-2, true), (-1, false)), -28448469722513184),
          ((-1, (-2, true), (0, false)), 86273422444244064),
          ((-1, (-2, true), (0, true)), 247494382635823776),
          ((-1, (-1, false), (-1, false)), -456560171549446944),
          ((-1, (-1, false), (-1, true)), 23573067392403792),
          ((-1, (-1, true), (-1, true)), 605082681714402336),
          ((-1, (-1, true), (0, true)), 30400192065472608),
          ((-1, (0, false), (0, true)), -29861521133523552),
          ((0, (-2, false), (-1, false)), -138294959559161040),
          ((0, (-2, false), (0, false)), -98017393389181680),
          ((0, (-2, true), (-1, false)), -151990652847058080),
          ((0, (-2, true), (-1, true)), 72090809646462336),
          ((0, (-2, true), (0, false)), -53973259457876400),
          ((0, (-2, true), (0, true)), 247494382635823776),
          ((0, (-1, false), (-1, false)), -409414036764639360),
          ((0, (-1, false), (-1, true)), -60261713198996160),
          ((0, (-1, false), (0, false)), 23573067392403792),
          ((0, (-1, true), (-1, true)), 652228816499209920),
          ((0, (-1, true), (0, false)), -53973259457876400),
          ((0, (0, true), (0, true)), -107946518915752800)]
        page := [((-2, -1, true, false), 52021537114916976),
          ((-2, 0, false, false), 98017393389181680),
          ((-2, 0, false, true), -247494382635823776),
          ((-2, 0, true, false), 151990652847058080),
          ((-2, 0, true, true), -301467642093700176),
          ((-1, -1, false, false), 456560171549446944),
          ((-1, -1, false, true), -652228816499209920),
          ((-1, -1, true, false), 409414036764639360),
          ((-1, -1, true, true), -605082681714402336),
          ((-1, 0, false, false), -23573067392403792),
          ((-1, 0, false, true), 29861521133523552),
          ((-1, 0, true, false), 60261713198996160),
          ((-1, 0, true, true), -53973259457876400),
          ((0, 0, false, true), 107946518915752800),
          ((0, 0, true, true), 107946518915752800)] } }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleanTriangleCertificates03_3_checked : cleanTriangleCertificateOK rangePrunedTriangleStateTable cleanTriangleCertificates03_3 = true := by
  apply cleanTriangleCertificate_check_parts <;> decide +kernel

def cleanTriangleCertificates03 : List CleanTriangleCertificate :=
  [cleanTriangleCertificates03_1, cleanTriangleCertificates03_2, cleanTriangleCertificates03_3]

theorem cleanTriangleCertificates03_checked : cleanTriangleCertificates03.all (cleanTriangleCertificateOK rangePrunedTriangleStateTable) = true := by
  simp only [cleanTriangleCertificates03, List.all_cons, List.all_nil, cleanTriangleCertificates03_1_checked, cleanTriangleCertificates03_2_checked, cleanTriangleCertificates03_3_checked, Bool.and_self]

#print axioms cleanTriangleCertificates03_checked

end LeapsInBounds.Proofs.BookRamsey611
