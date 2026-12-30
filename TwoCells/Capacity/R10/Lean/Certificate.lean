import Fork
namespace Repair
open Function Finset SumFive
set_option maxHeartbeats 30000000
set_option maxRecDepth 35000
noncomputable section
noncomputable def m0 : List Triple := [(21, 21, 21), (21, 386, 21), (21, 225, 21), (21, 152, 21)]
noncomputable def m1 : List Triple := [(25, 21, 525), (25, 16, 400), (25, 521, 525), (25, 621, 525), (25, 496, 525), (25, 196, 525)]
noncomputable def m2 : List Triple := [(26, 456, 156), (26, 429, 104), (26, 130, 130), (26, 379, 104), (26, 81, 156), (26, 404, 104), (26, 455, 130), (26, 479, 104), (26, 406, 156), (26, 581, 156), (26, 129, 104), (26, 105, 130)]
noncomputable def m3 : List Triple := [(45, 21, 525), (45, 16, 400), (45, 409, 239), (45, 379, 110), (45, 225, 21)]
noncomputable def m4 : List Triple := [(51, 297, 497), (51, 522, 497), (51, 72, 497), (51, 447, 497), (51, 608, 283), (51, 458, 283)]
noncomputable def m5 : List Triple := [(73, 277, 115), (73, 429, 85), (73, 225, 21), (73, 476, 64), (73, 478, 35)]
noncomputable def m6 : List Triple := [(78, 103, 104), (78, 237, 156), (78, 362, 156), (78, 112, 156), (78, 287, 156), (78, 478, 104)]
noncomputable def m7 : List Triple := [(82, 277, 35), (82, 429, 65), (82, 521, 337), (82, 447, 281), (82, 214, 176), (82, 557, 406), (82, 98, 369), (82, 478, 115)]
noncomputable def m8 : List Triple := [(113, 522, 201), (113, 259, 537), (113, 164, 419), (113, 526, 115), (113, 196, 247)]
noncomputable def m9 : List Triple := [(130, 103, 104), (130, 130, 130), (130, 100, 104), (130, 112, 104), (130, 164, 156), (130, 136, 130), (130, 152, 156), (130, 129, 130), (130, 105, 104)]
noncomputable def m10 : List Triple := [(134, 386, 384), (134, 100, 104), (134, 237, 247), (134, 517, 508), (134, 259, 256), (134, 214, 224), (134, 98, 80), (134, 320, 317)]
noncomputable def m11 : List Triple := [(135, 103, 103), (135, 100, 103), (135, 112, 103), (135, 105, 103)]
noncomputable def m12 : List Triple := [(141, 21, 21), (141, 379, 399), (141, 81, 80), (141, 362, 369), (141, 581, 590)]
noncomputable def m13 : List Triple := [(143, 130, 130), (143, 521, 523), (143, 237, 248)]
noncomputable def m14 : List Triple := [(153, 237, 406), (153, 482, 541), (153, 455, 590), (153, 458, 544), (153, 112, 281), (153, 152, 201)]
noncomputable def m15 : List Triple := [(158, 409, 508), (158, 277, 337), (158, 429, 419), (158, 100, 104), (158, 72, 613), (158, 608, 63), (158, 98, 537)]
noncomputable def m16 : List Triple := [(159, 100, 104), (159, 81, 247), (159, 249, 85), (159, 482, 537), (159, 479, 465), (159, 557, 115)]
noncomputable def m17 : List Triple := [(195, 522, 355), (195, 621, 281), (195, 225, 246), (195, 492, 586), (195, 259, 590), (195, 214, 47), (195, 136, 70)]
noncomputable def m18 : List Triple := [(198, 225, 246)]
noncomputable def m19 : List Triple := [(199, 72, 406), (199, 225, 246), (199, 549, 360), (199, 259, 586), (199, 164, 110), (199, 136, 64), (199, 152, 147)]
noncomputable def m20 : List Triple := [(206, 100, 104), (206, 404, 465), (206, 415, 281), (206, 492, 256), (206, 406, 247)]
noncomputable def m21 : List Triple := [(229, 249, 256), (229, 415, 35), (229, 447, 508), (229, 492, 63)]
noncomputable def m22 : List Triple := [(248, 225, 246), (248, 264, 47), (248, 517, 201), (248, 557, 399), (248, 196, 281)]
noncomputable def m23 : List Triple := [(259, 81, 47), (259, 415, 176), (259, 200, 283), (259, 129, 256)]
noncomputable def m24 : List Triple := [(263, 72, 110), (263, 482, 224), (263, 98, 35)]
noncomputable def m25 : List Triple := [(264, 521, 399), (264, 482, 201), (264, 362, 586), (264, 406, 176)]
noncomputable def m26 : List Triple := [(288, 237, 519), (288, 81, 194), (288, 447, 40), (288, 164, 544), (288, 526, 465), (288, 196, 147)]
noncomputable def m27 : List Triple := [(290, 21, 525), (290, 16, 400), (290, 608, 537), (290, 476, 247), (290, 214, 519), (290, 425, 246)]
noncomputable def m28 : List Triple := [(291, 386, 406), (291, 521, 281), (291, 476, 248), (291, 492, 514), (291, 425, 246), (291, 129, 369)]
noncomputable def m29 : List Triple := [(292, 409, 281), (292, 297, 497), (292, 429, 224), (292, 379, 248), (292, 482, 256), (292, 447, 35), (292, 517, 194), (292, 458, 355), (292, 425, 246), (292, 136, 537)]
noncomputable def m30 : List Triple := [(298, 621, 369), (298, 264, 247), (298, 362, 147), (298, 476, 239), (298, 517, 176), (298, 392, 556)]
noncomputable def m31 : List Triple := [(330, 277, 586), (330, 392, 40), (330, 496, 419), (330, 200, 283), (330, 557, 147), (330, 581, 248), (330, 478, 194)]
noncomputable def m32 : List Triple := [(333, 362, 115), (333, 492, 110), (333, 200, 283), (333, 526, 399), (333, 320, 247)]
noncomputable def m33 : List Triple := [(349, 72, 256), (349, 621, 35), (349, 549, 110), (349, 259, 311), (349, 284, 360), (349, 406, 508), (349, 320, 248)]
noncomputable def m34 : List Triple := [(351, 21, 246), (351, 130, 130), (351, 476, 176), (351, 214, 64), (351, 581, 256)]
noncomputable def m35 : List Triple := [(352, 72, 194), (352, 496, 317), (352, 455, 35), (352, 320, 115)]
noncomputable def m36 : List Triple := [(357, 249, 497), (357, 264, 283), (357, 362, 283), (357, 200, 283), (357, 129, 283)]
noncomputable def m37 : List Triple := [(367, 458, 80), (367, 425, 246)]
noncomputable def m38 : List Triple := [(400, 21, 525), (400, 16, 400), (400, 425, 525), (400, 479, 525)]
noncomputable def m39 : List Triple := [(403, 72, 586), (403, 455, 115), (403, 425, 525), (403, 284, 317), (403, 320, 35)]
noncomputable def m40 : List Triple := [(424, 429, 514), (424, 496, 465), (424, 200, 497), (424, 112, 369), (424, 479, 537)]
noncomputable def m41 : List Triple := [(430, 379, 590), (430, 521, 70), (430, 404, 541), (430, 264, 85), (430, 392, 115), (430, 496, 369), (430, 479, 519), (430, 164, 281), (430, 320, 537)]
noncomputable def m42 : List Triple := [(448, 362, 47), (448, 476, 614), (448, 200, 497), (448, 284, 406), (448, 287, 70)]
noncomputable def m43 : List Triple := [(501, 21, 21), (501, 297, 497), (501, 522, 147), (501, 237, 537), (501, 225, 525), (501, 259, 384), (501, 164, 614)]
noncomputable def m44 : List Triple := [(503, 225, 525), (503, 249, 537), (503, 362, 406), (503, 136, 508), (503, 98, 64), (503, 105, 40)]
noncomputable def m45 : List Triple := [(517, 297, 497), (517, 482, 281), (517, 406, 355), (517, 98, 65)]
noncomputable def m46 : List Triple := [(522, 521, 147), (522, 81, 64), (522, 549, 247), (522, 415, 369), (522, 557, 217), (522, 581, 194), (522, 129, 523)]
noncomputable def m47 : List Triple := [(528, 103, 104), (528, 621, 63), (528, 225, 525), (528, 608, 369), (528, 98, 514)]
noncomputable def m48 : List Triple := [(531, 297, 283), (531, 379, 369), (531, 621, 65), (531, 284, 590), (531, 526, 147)]
noncomputable def m49 : List Triple := [(566, 521, 556), (566, 81, 355), (566, 112, 514), (566, 152, 590), (566, 320, 201)]
noncomputable def m50 : List Triple := [(578, 409, 42), (578, 225, 525), (578, 362, 556), (578, 608, 519), (578, 496, 613), (578, 455, 65), (578, 320, 85)]
noncomputable def m51 : List Triple := [(603, 225, 525), (603, 98, 239), (603, 196, 63)]
noncomputable def m52 : List Triple := [(609, 259, 281), (609, 557, 40), (609, 581, 42)]
noncomputable def m53 : List Triple := [(616, 21, 246), (616, 415, 613), (616, 492, 614), (616, 98, 247), (616, 581, 40), (616, 129, 544)]
noncomputable def m54 : List Triple := [(622, 409, 147), (622, 249, 64), (622, 458, 248), (622, 557, 42), (622, 478, 337)]
noncomputable def m55 : List Triple := [(623, 429, 360), (623, 362, 247), (623, 496, 399), (623, 284, 256), (623, 105, 541)]
noncomputable def m56 : List Triple := [(21, 21, 21), (25, 21, 525), (45, 21, 525), (141, 21, 21), (290, 21, 525), (351, 21, 246), (400, 21, 525), (501, 21, 21), (616, 21, 246)]
noncomputable def m57 : List Triple := [(25, 16, 400), (45, 16, 400), (290, 16, 400), (400, 16, 400)]
noncomputable def m58 : List Triple := [(26, 456, 156)]
noncomputable def m59 : List Triple := [(45, 409, 239), (158, 409, 508), (292, 409, 281), (578, 409, 42), (622, 409, 147)]
noncomputable def m60 : List Triple := [(51, 297, 497), (292, 297, 497), (501, 297, 497), (517, 297, 497), (531, 297, 283)]
noncomputable def m61 : List Triple := [(73, 277, 115), (82, 277, 35), (158, 277, 337), (330, 277, 586)]
noncomputable def m62 : List Triple := [(78, 103, 104), (130, 103, 104), (135, 103, 103), (528, 103, 104)]
noncomputable def m63 : List Triple := [(26, 429, 104), (73, 429, 85), (82, 429, 65), (158, 429, 419), (292, 429, 224), (424, 429, 514), (623, 429, 360)]
noncomputable def m64 : List Triple := [(51, 522, 497), (113, 522, 201), (195, 522, 355), (501, 522, 147)]
noncomputable def m65 : List Triple := [(26, 130, 130), (130, 130, 130), (143, 130, 130), (351, 130, 130)]
noncomputable def m66 : List Triple := [(21, 386, 21), (134, 386, 384), (291, 386, 406)]
noncomputable def m67 : List Triple := [(130, 100, 104), (134, 100, 104), (135, 100, 103), (158, 100, 104), (159, 100, 104), (206, 100, 104)]
noncomputable def m68 : List Triple := [(26, 379, 104), (45, 379, 110), (141, 379, 399), (292, 379, 248), (430, 379, 590), (531, 379, 369)]
noncomputable def m69 : List Triple := [(25, 521, 525), (82, 521, 337), (143, 521, 523), (264, 521, 399), (291, 521, 281), (430, 521, 70), (522, 521, 147), (566, 521, 556)]
noncomputable def m70 : List Triple := [(78, 237, 156), (134, 237, 247), (143, 237, 248), (153, 237, 406), (288, 237, 519), (501, 237, 537)]
noncomputable def m71 : List Triple := [(51, 72, 497), (158, 72, 613), (199, 72, 406), (263, 72, 110), (349, 72, 256), (352, 72, 194), (403, 72, 586)]
noncomputable def m72 : List Triple := [(26, 81, 156), (141, 81, 80), (159, 81, 247), (259, 81, 47), (288, 81, 194), (522, 81, 64), (566, 81, 355)]
noncomputable def m73 : List Triple := [(25, 621, 525), (195, 621, 281), (298, 621, 369), (349, 621, 35), (528, 621, 63), (531, 621, 65)]
noncomputable def m74 : List Triple := [(21, 225, 21), (45, 225, 21), (73, 225, 21), (195, 225, 246), (198, 225, 246), (199, 225, 246), (248, 225, 246), (501, 225, 525), (503, 225, 525), (528, 225, 525), (578, 225, 525), (603, 225, 525)]
noncomputable def m75 : List Triple := [(199, 549, 360), (349, 549, 110), (522, 549, 247)]
noncomputable def m76 : List Triple := [(26, 404, 104), (206, 404, 465), (430, 404, 541)]
noncomputable def m77 : List Triple := [(159, 249, 85), (229, 249, 256), (357, 249, 497), (503, 249, 537), (622, 249, 64)]
noncomputable def m78 : List Triple := [(248, 264, 47), (298, 264, 247), (357, 264, 283), (430, 264, 85)]
noncomputable def m79 : List Triple := [(206, 415, 281), (229, 415, 35), (259, 415, 176), (522, 415, 369), (616, 415, 613)]
noncomputable def m80 : List Triple := [(153, 482, 541), (159, 482, 537), (263, 482, 224), (264, 482, 201), (292, 482, 256), (517, 482, 281)]
noncomputable def m81 : List Triple := [(78, 362, 156), (141, 362, 369), (264, 362, 586), (298, 362, 147), (333, 362, 115), (357, 362, 283), (448, 362, 47), (503, 362, 406), (578, 362, 556), (623, 362, 247)]
noncomputable def m82 : List Triple := [(51, 447, 497), (82, 447, 281), (229, 447, 508), (288, 447, 40), (292, 447, 35)]
noncomputable def m83 : List Triple := [(51, 608, 283), (158, 608, 63), (290, 608, 537), (528, 608, 369), (578, 608, 519)]
noncomputable def m84 : List Triple := [(73, 476, 64), (290, 476, 247), (291, 476, 248), (298, 476, 239), (351, 476, 176), (448, 476, 614)]
noncomputable def m85 : List Triple := [(134, 517, 508), (248, 517, 201), (292, 517, 194), (298, 517, 176)]
noncomputable def m86 : List Triple := [(298, 392, 556), (330, 392, 40), (430, 392, 115)]
noncomputable def m87 : List Triple := [(25, 496, 525), (330, 496, 419), (352, 496, 317), (424, 496, 465), (430, 496, 369), (578, 496, 613), (623, 496, 399)]
noncomputable def m88 : List Triple := [(195, 492, 586), (206, 492, 256), (229, 492, 63), (291, 492, 514), (333, 492, 110), (616, 492, 614)]
noncomputable def m89 : List Triple := [(113, 259, 537), (134, 259, 256), (195, 259, 590), (199, 259, 586), (349, 259, 311), (501, 259, 384), (609, 259, 281)]
noncomputable def m90 : List Triple := [(82, 214, 176), (134, 214, 224), (195, 214, 47), (290, 214, 519), (351, 214, 64)]
noncomputable def m91 : List Triple := [(26, 455, 130), (153, 455, 590), (352, 455, 35), (403, 455, 115), (578, 455, 65)]
noncomputable def m92 : List Triple := [(259, 200, 283), (330, 200, 283), (333, 200, 283), (357, 200, 283), (424, 200, 497), (448, 200, 497)]
noncomputable def m93 : List Triple := [(51, 458, 283), (153, 458, 544), (292, 458, 355), (367, 458, 80), (622, 458, 248)]
noncomputable def m94 : List Triple := [(290, 425, 246), (291, 425, 246), (292, 425, 246), (367, 425, 246), (400, 425, 525), (403, 425, 525)]
noncomputable def m95 : List Triple := [(349, 284, 360), (403, 284, 317), (448, 284, 406), (531, 284, 590), (623, 284, 256)]
noncomputable def m96 : List Triple := [(78, 112, 156), (130, 112, 104), (135, 112, 103), (153, 112, 281), (424, 112, 369), (566, 112, 514)]
noncomputable def m97 : List Triple := [(26, 479, 104), (159, 479, 465), (400, 479, 525), (424, 479, 537), (430, 479, 519)]
noncomputable def m98 : List Triple := [(78, 287, 156), (448, 287, 70)]
noncomputable def m99 : List Triple := [(113, 164, 419), (130, 164, 156), (199, 164, 110), (288, 164, 544), (430, 164, 281), (501, 164, 614)]
noncomputable def m100 : List Triple := [(130, 136, 130), (195, 136, 70), (199, 136, 64), (292, 136, 537), (503, 136, 508)]
noncomputable def m101 : List Triple := [(26, 406, 156), (206, 406, 247), (264, 406, 176), (349, 406, 508), (517, 406, 355)]
noncomputable def m102 : List Triple := [(82, 557, 406), (159, 557, 115), (248, 557, 399), (330, 557, 147), (522, 557, 217), (609, 557, 40), (622, 557, 42)]
noncomputable def m103 : List Triple := [(82, 98, 369), (134, 98, 80), (158, 98, 537), (263, 98, 35), (503, 98, 64), (517, 98, 65), (528, 98, 514), (603, 98, 239), (616, 98, 247)]
noncomputable def m104 : List Triple := [(113, 526, 115), (288, 526, 465), (333, 526, 399), (531, 526, 147)]
noncomputable def m105 : List Triple := [(21, 152, 21), (130, 152, 156), (153, 152, 201), (199, 152, 147), (566, 152, 590)]
noncomputable def m106 : List Triple := [(134, 320, 317), (333, 320, 247), (349, 320, 248), (352, 320, 115), (403, 320, 35), (430, 320, 537), (566, 320, 201), (578, 320, 85)]
noncomputable def m107 : List Triple := [(25, 196, 525), (113, 196, 247), (248, 196, 281), (288, 196, 147), (603, 196, 63)]
noncomputable def m108 : List Triple := [(26, 581, 156), (141, 581, 590), (330, 581, 248), (351, 581, 256), (522, 581, 194), (609, 581, 42), (616, 581, 40)]
noncomputable def m109 : List Triple := [(26, 129, 104), (130, 129, 130), (259, 129, 256), (291, 129, 369), (357, 129, 283), (522, 129, 523), (616, 129, 544)]
noncomputable def m110 : List Triple := [(73, 478, 35), (78, 478, 104), (82, 478, 115), (330, 478, 194), (622, 478, 337)]
noncomputable def m111 : List Triple := [(26, 105, 130), (130, 105, 104), (135, 105, 103), (503, 105, 40), (623, 105, 541)]
noncomputable def m112 : List Triple := [(21, 21, 21), (21, 386, 21), (21, 225, 21), (21, 152, 21), (45, 225, 21), (73, 225, 21), (141, 21, 21), (501, 21, 21)]
noncomputable def m113 : List Triple := [(25, 16, 400), (45, 16, 400), (290, 16, 400), (400, 16, 400)]
noncomputable def m114 : List Triple := [(26, 456, 156), (26, 81, 156), (26, 406, 156), (26, 581, 156), (78, 237, 156), (78, 362, 156), (78, 112, 156), (78, 287, 156), (130, 164, 156), (130, 152, 156)]
noncomputable def m115 : List Triple := [(45, 409, 239), (298, 476, 239), (603, 98, 239)]
noncomputable def m116 : List Triple := [(51, 297, 497), (51, 522, 497), (51, 72, 497), (51, 447, 497), (292, 297, 497), (357, 249, 497), (424, 200, 497), (448, 200, 497), (501, 297, 497), (517, 297, 497)]
noncomputable def m117 : List Triple := [(73, 277, 115), (82, 478, 115), (113, 526, 115), (159, 557, 115), (333, 362, 115), (352, 320, 115), (403, 455, 115), (430, 392, 115)]
noncomputable def m118 : List Triple := [(26, 429, 104), (26, 379, 104), (26, 404, 104), (26, 479, 104), (26, 129, 104), (78, 103, 104), (78, 478, 104), (130, 103, 104), (130, 100, 104), (130, 112, 104), (130, 105, 104), (134, 100, 104), (158, 100, 104), (159, 100, 104), (206, 100, 104), (528, 103, 104)]
noncomputable def m119 : List Triple := [(82, 429, 65), (517, 98, 65), (531, 621, 65), (578, 455, 65)]
noncomputable def m120 : List Triple := [(113, 522, 201), (153, 152, 201), (248, 517, 201), (264, 482, 201), (566, 320, 201)]
noncomputable def m121 : List Triple := [(26, 130, 130), (26, 455, 130), (26, 105, 130), (130, 130, 130), (130, 136, 130), (130, 129, 130), (143, 130, 130), (351, 130, 130)]
noncomputable def m122 : List Triple := [(134, 386, 384), (501, 259, 384)]
noncomputable def m123 : List Triple := [(135, 103, 103), (135, 100, 103), (135, 112, 103), (135, 105, 103)]
noncomputable def m124 : List Triple := [(141, 379, 399), (248, 557, 399), (264, 521, 399), (333, 526, 399), (623, 496, 399)]
noncomputable def m125 : List Triple := [(143, 521, 523), (522, 129, 523)]
noncomputable def m126 : List Triple := [(82, 557, 406), (153, 237, 406), (199, 72, 406), (291, 386, 406), (448, 284, 406), (503, 362, 406)]
noncomputable def m127 : List Triple := [(158, 72, 613), (578, 496, 613), (616, 415, 613)]
noncomputable def m128 : List Triple := [(113, 196, 247), (134, 237, 247), (159, 81, 247), (206, 406, 247), (290, 476, 247), (298, 264, 247), (333, 320, 247), (522, 549, 247), (616, 98, 247), (623, 362, 247)]
noncomputable def m129 : List Triple := [(82, 447, 281), (153, 112, 281), (195, 621, 281), (206, 415, 281), (248, 196, 281), (291, 521, 281), (292, 409, 281), (430, 164, 281), (517, 482, 281), (609, 259, 281)]
noncomputable def m130 : List Triple := [(195, 225, 246), (198, 225, 246), (199, 225, 246), (248, 225, 246), (290, 425, 246), (291, 425, 246), (292, 425, 246), (351, 21, 246), (367, 425, 246), (616, 21, 246)]
noncomputable def m131 : List Triple := [(199, 549, 360), (349, 284, 360), (623, 429, 360)]
noncomputable def m132 : List Triple := [(159, 479, 465), (206, 404, 465), (288, 526, 465), (424, 496, 465)]
noncomputable def m133 : List Triple := [(134, 259, 256), (206, 492, 256), (229, 249, 256), (259, 129, 256), (292, 482, 256), (349, 72, 256), (351, 581, 256), (623, 284, 256)]
noncomputable def m134 : List Triple := [(195, 214, 47), (248, 264, 47), (259, 81, 47), (448, 362, 47)]
noncomputable def m135 : List Triple := [(82, 214, 176), (259, 415, 176), (264, 406, 176), (298, 517, 176), (351, 476, 176)]
noncomputable def m136 : List Triple := [(134, 214, 224), (263, 482, 224), (292, 429, 224)]
noncomputable def m137 : List Triple := [(195, 492, 586), (199, 259, 586), (264, 362, 586), (330, 277, 586), (403, 72, 586)]
noncomputable def m138 : List Triple := [(288, 447, 40), (330, 392, 40), (503, 105, 40), (609, 557, 40), (616, 581, 40)]
noncomputable def m139 : List Triple := [(113, 259, 537), (158, 98, 537), (159, 482, 537), (290, 608, 537), (292, 136, 537), (424, 479, 537), (430, 320, 537), (501, 237, 537), (503, 249, 537)]
noncomputable def m140 : List Triple := [(143, 237, 248), (291, 476, 248), (292, 379, 248), (330, 581, 248), (349, 320, 248), (622, 458, 248)]
noncomputable def m141 : List Triple := [(288, 81, 194), (292, 517, 194), (330, 478, 194), (352, 72, 194), (522, 581, 194)]
noncomputable def m142 : List Triple := [(298, 392, 556), (566, 521, 556), (578, 362, 556)]
noncomputable def m143 : List Triple := [(113, 164, 419), (158, 429, 419), (330, 496, 419)]
noncomputable def m144 : List Triple := [(45, 379, 110), (199, 164, 110), (263, 72, 110), (333, 492, 110), (349, 549, 110)]
noncomputable def m145 : List Triple := [(349, 259, 311)]
noncomputable def m146 : List Triple := [(73, 476, 64), (199, 136, 64), (351, 214, 64), (503, 98, 64), (522, 81, 64), (622, 249, 64)]
noncomputable def m147 : List Triple := [(73, 478, 35), (82, 277, 35), (229, 415, 35), (263, 98, 35), (292, 447, 35), (349, 621, 35), (352, 455, 35), (403, 320, 35)]
noncomputable def m148 : List Triple := [(51, 608, 283), (51, 458, 283), (259, 200, 283), (330, 200, 283), (333, 200, 283), (357, 264, 283), (357, 362, 283), (357, 200, 283), (357, 129, 283), (531, 297, 283)]
noncomputable def m149 : List Triple := [(134, 98, 80), (141, 81, 80), (367, 458, 80)]
noncomputable def m150 : List Triple := [(25, 21, 525), (25, 521, 525), (25, 621, 525), (25, 496, 525), (25, 196, 525), (45, 21, 525), (290, 21, 525), (400, 21, 525), (400, 425, 525), (400, 479, 525), (403, 425, 525), (501, 225, 525), (503, 225, 525), (528, 225, 525), (578, 225, 525), (603, 225, 525)]
noncomputable def m151 : List Triple := [(134, 320, 317), (352, 496, 317), (403, 284, 317)]
noncomputable def m152 : List Triple := [(82, 98, 369), (141, 362, 369), (291, 129, 369), (298, 621, 369), (424, 112, 369), (430, 496, 369), (522, 415, 369), (528, 608, 369), (531, 379, 369)]
noncomputable def m153 : List Triple := [(288, 237, 519), (290, 214, 519), (430, 479, 519), (578, 608, 519)]
noncomputable def m154 : List Triple := [(195, 136, 70), (430, 521, 70), (448, 287, 70)]
noncomputable def m155 : List Triple := [(448, 476, 614), (501, 164, 614), (616, 492, 614)]
noncomputable def m156 : List Triple := [(134, 517, 508), (158, 409, 508), (229, 447, 508), (349, 406, 508), (503, 136, 508)]
noncomputable def m157 : List Triple := [(195, 522, 355), (292, 458, 355), (517, 406, 355), (566, 81, 355)]
noncomputable def m158 : List Triple := [(522, 557, 217)]
noncomputable def m159 : List Triple := [(291, 492, 514), (424, 429, 514), (528, 98, 514), (566, 112, 514)]
noncomputable def m160 : List Triple := [(199, 152, 147), (288, 196, 147), (298, 362, 147), (330, 557, 147), (501, 522, 147), (522, 521, 147), (531, 526, 147), (622, 409, 147)]
noncomputable def m161 : List Triple := [(141, 581, 590), (153, 455, 590), (195, 259, 590), (430, 379, 590), (531, 284, 590), (566, 152, 590)]
noncomputable def m162 : List Triple := [(73, 429, 85), (159, 249, 85), (430, 264, 85), (578, 320, 85)]
noncomputable def m163 : List Triple := [(158, 608, 63), (229, 492, 63), (528, 621, 63), (603, 196, 63)]
noncomputable def m164 : List Triple := [(578, 409, 42), (609, 581, 42), (622, 557, 42)]
noncomputable def m165 : List Triple := [(153, 458, 544), (288, 164, 544), (616, 129, 544)]
noncomputable def m166 : List Triple := [(82, 521, 337), (158, 277, 337), (622, 478, 337)]
noncomputable def m167 : List Triple := [(153, 482, 541), (430, 404, 541), (623, 105, 541)]

noncomputable def menu (i : ℕ) := if i<168 then (if i<84 then (if i<42 then (if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then m0 else m1) else (if i<3 then m2 else (if i<4 then m3 else m4))) else (if i<7 then (if i<6 then m5 else m6) else (if i<8 then m7 else (if i<9 then m8 else m9)))) else (if i<15 then (if i<12 then (if i<11 then m10 else m11) else (if i<13 then m12 else (if i<14 then m13 else m14))) else (if i<18 then (if i<16 then m15 else (if i<17 then m16 else m17)) else (if i<19 then m18 else (if i<20 then m19 else m20))))) else (if i<31 then (if i<26 then (if i<23 then (if i<22 then m21 else m22) else (if i<24 then m23 else (if i<25 then m24 else m25))) else (if i<28 then (if i<27 then m26 else m27) else (if i<29 then m28 else (if i<30 then m29 else m30)))) else (if i<36 then (if i<33 then (if i<32 then m31 else m32) else (if i<34 then m33 else (if i<35 then m34 else m35))) else (if i<39 then (if i<37 then m36 else (if i<38 then m37 else m38)) else (if i<40 then m39 else (if i<41 then m40 else m41)))))) else (if i<63 then (if i<52 then (if i<47 then (if i<44 then (if i<43 then m42 else m43) else (if i<45 then m44 else (if i<46 then m45 else m46))) else (if i<49 then (if i<48 then m47 else m48) else (if i<50 then m49 else (if i<51 then m50 else m51)))) else (if i<57 then (if i<54 then (if i<53 then m52 else m53) else (if i<55 then m54 else (if i<56 then m55 else m56))) else (if i<60 then (if i<58 then m57 else (if i<59 then m58 else m59)) else (if i<61 then m60 else (if i<62 then m61 else m62))))) else (if i<73 then (if i<68 then (if i<65 then (if i<64 then m63 else m64) else (if i<66 then m65 else (if i<67 then m66 else m67))) else (if i<70 then (if i<69 then m68 else m69) else (if i<71 then m70 else (if i<72 then m71 else m72)))) else (if i<78 then (if i<75 then (if i<74 then m73 else m74) else (if i<76 then m75 else (if i<77 then m76 else m77))) else (if i<81 then (if i<79 then m78 else (if i<80 then m79 else m80)) else (if i<82 then m81 else (if i<83 then m82 else m83))))))) else (if i<126 then (if i<105 then (if i<94 then (if i<89 then (if i<86 then (if i<85 then m84 else m85) else (if i<87 then m86 else (if i<88 then m87 else m88))) else (if i<91 then (if i<90 then m89 else m90) else (if i<92 then m91 else (if i<93 then m92 else m93)))) else (if i<99 then (if i<96 then (if i<95 then m94 else m95) else (if i<97 then m96 else (if i<98 then m97 else m98))) else (if i<102 then (if i<100 then m99 else (if i<101 then m100 else m101)) else (if i<103 then m102 else (if i<104 then m103 else m104))))) else (if i<115 then (if i<110 then (if i<107 then (if i<106 then m105 else m106) else (if i<108 then m107 else (if i<109 then m108 else m109))) else (if i<112 then (if i<111 then m110 else m111) else (if i<113 then m112 else (if i<114 then m113 else m114)))) else (if i<120 then (if i<117 then (if i<116 then m115 else m116) else (if i<118 then m117 else (if i<119 then m118 else m119))) else (if i<123 then (if i<121 then m120 else (if i<122 then m121 else m122)) else (if i<124 then m123 else (if i<125 then m124 else m125)))))) else (if i<147 then (if i<136 then (if i<131 then (if i<128 then (if i<127 then m126 else m127) else (if i<129 then m128 else (if i<130 then m129 else m130))) else (if i<133 then (if i<132 then m131 else m132) else (if i<134 then m133 else (if i<135 then m134 else m135)))) else (if i<141 then (if i<138 then (if i<137 then m136 else m137) else (if i<139 then m138 else (if i<140 then m139 else m140))) else (if i<144 then (if i<142 then m141 else (if i<143 then m142 else m143)) else (if i<145 then m144 else (if i<146 then m145 else m146))))) else (if i<157 then (if i<152 then (if i<149 then (if i<148 then m147 else m148) else (if i<150 then m149 else (if i<151 then m150 else m151))) else (if i<154 then (if i<153 then m152 else m153) else (if i<155 then m154 else (if i<156 then m155 else m156)))) else (if i<162 then (if i<159 then (if i<158 then m157 else m158) else (if i<160 then m159 else (if i<161 then m160 else m161))) else (if i<165 then (if i<163 then m162 else (if i<164 then m163 else m164)) else (if i<166 then m165 else (if i<167 then m166 else m167)))))))) else m0

noncomputable def node0 : Fork := .ask 126 (fun _ => .done)
noncomputable def node1 : Fork := .ask 25 (fun _ => node0)
noncomputable def node2 : Fork := .ask 85 (fun _ => node1)
noncomputable def node3 : Fork := .ask 105 (fun _ => node2)
noncomputable def node4 : Fork := .ask 159 (fun _ => node3)
noncomputable def node5 : Fork := .ask 136 (fun _ => node4)
noncomputable def node6 : Fork := .ask 4 (fun _ => .done)
noncomputable def node7 : Fork := .ask 45 (fun _ => node6)
noncomputable def node8 : Fork := .ask 17 (fun _ => node7)
noncomputable def node9 : Fork := .ask 47 (fun _ => node8)
noncomputable def node10 : Fork := .ask 27 (fun _ => node9)
noncomputable def node11 : Fork := .ask 34 (fun _ => node10)
noncomputable def node12 : Fork := .ask 65 (fun _ => .done)
noncomputable def node13 : Fork := .ask 9 (fun t => if t == (130, 130, 130) then node11 else node12)
noncomputable def node14 : Fork := .ask 165 (fun _ => node13)
noncomputable def node15 : Fork := .ask 155 (fun _ => node14)
noncomputable def node16 : Fork := .ask 144 (fun _ => node15)
noncomputable def node17 : Fork := .ask 24 (fun t => if t == (263, 72, 110) then node5 else node16)
noncomputable def node18 : Fork := .ask 115 (fun _ => node17)
noncomputable def node19 : Fork := .ask 9 (fun _ => .done)
noncomputable def node20 : Fork := .ask 32 (fun _ => .done)
noncomputable def node21 : Fork := .ask 36 (fun _ => node20)
noncomputable def node22 : Fork := .ask 53 (fun _ => node21)
noncomputable def node23 : Fork := .ask 43 (fun _ => node22)
noncomputable def node24 : Fork := .ask 4 (fun _ => node23)
noncomputable def node25 : Fork := .ask 138 (fun _ => node24)
noncomputable def node26 : Fork := .ask 104 (fun _ => node25)
noncomputable def node27 : Fork := .ask 87 (fun _ => node26)
noncomputable def node28 : Fork := .ask 50 (fun _ => node27)
noncomputable def node29 : Fork := .ask 41 (fun _ => node28)
noncomputable def node30 : Fork := .ask 27 (fun _ => node29)
noncomputable def node31 : Fork := .ask 1 (fun _ => node30)
noncomputable def node32 : Fork := .ask 94 (fun _ => node31)
noncomputable def node33 : Fork := .ask 95 (fun _ => node32)
noncomputable def node34 : Fork := .ask 55 (fun _ => node33)
noncomputable def node35 : Fork := .ask 20 (fun _ => node34)
noncomputable def node36 : Fork := .ask 21 (fun _ => node35)
noncomputable def node37 : Fork := .ask 100 (fun _ => node36)
noncomputable def node38 : Fork := .ask 72 (fun _ => node37)
noncomputable def node39 : Fork := .ask 85 (fun _ => node38)
noncomputable def node40 : Fork := .ask 30 (fun _ => node39)
noncomputable def node41 : Fork := .ask 79 (fun _ => node40)
noncomputable def node42 : Fork := .ask 91 (fun _ => node41)
noncomputable def node43 : Fork := .ask 14 (fun _ => node42)
noncomputable def node44 : Fork := .ask 24 (fun _ => node43)
noncomputable def node45 : Fork := .ask 15 (fun _ => node44)
noncomputable def node46 : Fork := .ask 47 (fun _ => node45)
noncomputable def node47 : Fork := .ask 7 (fun _ => node46)
noncomputable def node48 : Fork := .ask 96 (fun _ => node47)
noncomputable def node49 : Fork := .ask 17 (fun _ => node48)
noncomputable def node50 : Fork := .ask 25 (fun _ => node49)
noncomputable def node51 : Fork := .ask 157 (fun _ => node50)
noncomputable def node52 : Fork := .ask 105 (fun _ => node51)
noncomputable def node53 : Fork := .ask 165 (fun _ => .done)
noncomputable def node54 : Fork := .ask 155 (fun _ => node53)
noncomputable def node55 : Fork := .ask 8 (fun t => if t == (113, 522, 201) then node52 else node54)
noncomputable def node56 : Fork := .ask 49 (fun _ => .done)
noncomputable def node57 : Fork := .ask 48 (fun _ => node56)
noncomputable def node58 : Fork := .ask 45 (fun _ => node57)
noncomputable def node59 : Fork := .ask 44 (fun _ => node58)
noncomputable def node60 : Fork := .ask 40 (fun _ => node59)
noncomputable def node61 : Fork := .ask 36 (fun _ => node60)
noncomputable def node62 : Fork := .ask 29 (fun _ => node61)
noncomputable def node63 : Fork := .ask 21 (fun _ => node62)
noncomputable def node64 : Fork := .ask 4 (fun _ => node63)
noncomputable def node65 : Fork := .ask 26 (fun _ => node64)
noncomputable def node66 : Fork := .ask 20 (fun _ => node65)
noncomputable def node67 : Fork := .ask 16 (fun _ => node66)
noncomputable def node68 : Fork := .ask 41 (fun _ => node67)
noncomputable def node69 : Fork := .ask 55 (fun _ => node68)
noncomputable def node70 : Fork := .ask 14 (fun _ => node69)
noncomputable def node71 : Fork := .ask 50 (fun _ => node70)
noncomputable def node72 : Fork := .ask 30 (fun _ => node71)
noncomputable def node73 : Fork := .ask 25 (fun _ => node72)
noncomputable def node74 : Fork := .ask 79 (fun _ => node73)
noncomputable def node75 : Fork := .ask 53 (fun _ => node74)
noncomputable def node76 : Fork := .ask 47 (fun _ => node75)
noncomputable def node77 : Fork := .ask 17 (fun _ => node76)
noncomputable def node78 : Fork := .ask 8 (fun _ => node77)
noncomputable def node79 : Fork := .ask 35 (fun _ => node78)
noncomputable def node80 : Fork := .ask 15 (fun _ => node79)
noncomputable def node81 : Fork := .ask 27 (fun _ => node80)
noncomputable def node82 : Fork := .ask 1 (fun _ => node81)
noncomputable def node83 : Fork := .ask 94 (fun _ => node82)
noncomputable def node84 : Fork := .ask 151 (fun _ => node83)
noncomputable def node85 : Fork := .ask 61 (fun _ => node84)
noncomputable def node86 : Fork := .ask 143 (fun _ => node85)
noncomputable def node87 : Fork := .ask 155 (fun _ => node86)
noncomputable def node88 : Fork := .ask 144 (fun _ => node87)
noncomputable def node89 : Fork := .ask 136 (fun _ => node88)
noncomputable def node90 : Fork := .ask 5 (fun t => if t == (73, 277, 115) then node55 else node89)
noncomputable def node91 : Fork := .ask 65 (fun _ => node90)
noncomputable def node92 : Fork := .ask 54 (fun _ => node91)
noncomputable def node93 : Fork := .ask 34 (fun t => if t == (351, 130, 130) then node19 else node92)
noncomputable def node94 : Fork := .ask 165 (fun _ => .done)
noncomputable def node95 : Fork := .ask 155 (fun _ => node94)
noncomputable def node96 : Fork := .ask 27 (fun _ => .done)
noncomputable def node97 : Fork := .ask 50 (fun _ => node96)
noncomputable def node98 : Fork := .ask 1 (fun _ => node97)
noncomputable def node99 : Fork := .ask 48 (fun _ => node98)
noncomputable def node100 : Fork := .ask 78 (fun _ => node99)
noncomputable def node101 : Fork := .ask 86 (fun _ => node100)
noncomputable def node102 : Fork := .ask 143 (fun _ => node101)
noncomputable def node103 : Fork := .ask 136 (fun _ => node102)
noncomputable def node104 : Fork := .ask 9 (fun _ => .done)
noncomputable def node105 : Fork := .ask 34 (fun _ => node104)
noncomputable def node106 : Fork := .ask 21 (fun _ => node105)
noncomputable def node107 : Fork := .ask 54 (fun _ => node106)
noncomputable def node108 : Fork := .ask 5 (fun t => if t == (73, 429, 85) then node103 else node107)
noncomputable def node109 : Fork := .ask 8 (fun t => if t == (113, 164, 419) then node95 else node108)
noncomputable def node110 : Fork := .ask 105 (fun _ => node109)
noncomputable def node111 : Fork := .ask 22 (fun t => if t == (248, 264, 47) then node93 else node110)
noncomputable def node112 : Fork := .ask 51 (fun _ => node111)
noncomputable def node113 : Fork := .ask 3 (fun t => if t == (45, 16, 400) then node18 else node112)
noncomputable def node114 : Fork := .ask 140 (fun _ => node113)
noncomputable def node115 : Fork := .ask 105 (fun _ => .done)
noncomputable def node116 : Fork := .ask 96 (fun _ => node115)
noncomputable def node117 : Fork := .ask 126 (fun _ => node116)
noncomputable def node118 : Fork := .ask 12 (fun t => if t == (141, 379, 399) then node114 else node117)
noncomputable def node119 : Fork := .ask 67 (fun _ => node118)
noncomputable def node120 : Fork := .ask 67 (fun _ => .done)
noncomputable def node121 : Fork := .ask 62 (fun _ => node120)
noncomputable def node122 : Fork := .ask 6 (fun t => if t == (78, 103, 104) then node119 else node121)
noncomputable def node123 : Fork := .ask 9 (fun _ => .done)
noncomputable def node124 : Fork := .ask 94 (fun _ => .done)
noncomputable def node125 : Fork := .ask 143 (fun _ => .done)
noncomputable def node126 : Fork := .ask 35 (fun _ => node125)
noncomputable def node127 : Fork := .ask 7 (fun _ => node126)
noncomputable def node128 : Fork := .ask 5 (fun _ => node127)
noncomputable def node129 : Fork := .ask 104 (fun _ => node128)
noncomputable def node130 : Fork := .ask 76 (fun _ => node129)
noncomputable def node131 : Fork := .ask 111 (fun _ => node130)
noncomputable def node132 : Fork := .ask 59 (fun _ => node131)
noncomputable def node133 : Fork := .ask 100 (fun _ => node132)
noncomputable def node134 : Fork := .ask 136 (fun _ => node133)
noncomputable def node135 : Fork := .ask 36 (fun _ => .done)
noncomputable def node136 : Fork := .ask 4 (fun _ => node135)
noncomputable def node137 : Fork := .ask 45 (fun _ => node136)
noncomputable def node138 : Fork := .ask 163 (fun _ => .done)
noncomputable def node139 : Fork := .ask 47 (fun _ => node138)
noncomputable def node140 : Fork := .ask 17 (fun t => if t == (195, 522, 355) then node137 else node139)
noncomputable def node141 : Fork := .ask 165 (fun _ => node140)
noncomputable def node142 : Fork := .ask 155 (fun _ => node141)
noncomputable def node143 : Fork := .ask 144 (fun _ => node142)
noncomputable def node144 : Fork := .ask 24 (fun t => if t == (263, 72, 110) then node134 else node143)
noncomputable def node145 : Fork := .ask 3 (fun t => if t == (45, 21, 525) then node124 else node144)
noncomputable def node146 : Fork := .ask 4 (fun _ => .done)
noncomputable def node147 : Fork := .ask 40 (fun _ => node146)
noncomputable def node148 : Fork := .ask 41 (fun _ => node147)
noncomputable def node149 : Fork := .ask 50 (fun _ => node148)
noncomputable def node150 : Fork := .ask 47 (fun _ => node149)
noncomputable def node151 : Fork := .ask 49 (fun _ => node150)
noncomputable def node152 : Fork := .ask 16 (fun _ => node151)
noncomputable def node153 : Fork := .ask 76 (fun _ => node152)
noncomputable def node154 : Fork := .ask 111 (fun _ => node153)
noncomputable def node155 : Fork := .ask 21 (fun _ => node154)
noncomputable def node156 : Fork := .ask 100 (fun _ => node155)
noncomputable def node157 : Fork := .ask 14 (fun _ => node156)
noncomputable def node158 : Fork := .ask 35 (fun _ => node157)
noncomputable def node159 : Fork := .ask 85 (fun _ => node158)
noncomputable def node160 : Fork := .ask 86 (fun _ => node159)
noncomputable def node161 : Fork := .ask 143 (fun _ => node160)
noncomputable def node162 : Fork := .ask 136 (fun _ => node161)
noncomputable def node163 : Fork := .ask 47 (fun _ => .done)
noncomputable def node164 : Fork := .ask 7 (fun t => if t == (82, 429, 65) then node162 else node163)
noncomputable def node165 : Fork := .ask 161 (fun _ => .done)
noncomputable def node166 : Fork := .ask 35 (fun _ => node165)
noncomputable def node167 : Fork := .ask 95 (fun _ => node166)
noncomputable def node168 : Fork := .ask 104 (fun _ => node167)
noncomputable def node169 : Fork := .ask 76 (fun _ => node168)
noncomputable def node170 : Fork := .ask 111 (fun _ => node169)
noncomputable def node171 : Fork := .ask 100 (fun _ => node170)
noncomputable def node172 : Fork := .ask 85 (fun _ => node171)
noncomputable def node173 : Fork := .ask 25 (fun _ => node172)
noncomputable def node174 : Fork := .ask 17 (fun t => if t == (195, 621, 281) then node164 else node173)
noncomputable def node175 : Fork := .ask 22 (fun _ => node174)
noncomputable def node176 : Fork := .ask 165 (fun _ => .done)
noncomputable def node177 : Fork := .ask 155 (fun _ => node176)
noncomputable def node178 : Fork := .ask 8 (fun t => if t == (113, 522, 201) then node175 else node177)
noncomputable def node179 : Fork := .ask 56 (fun _ => .done)
noncomputable def node180 : Fork := .ask 94 (fun _ => node179)
noncomputable def node181 : Fork := .ask 151 (fun _ => node180)
noncomputable def node182 : Fork := .ask 61 (fun _ => node181)
noncomputable def node183 : Fork := .ask 143 (fun _ => node182)
noncomputable def node184 : Fork := .ask 155 (fun _ => node183)
noncomputable def node185 : Fork := .ask 144 (fun _ => node184)
noncomputable def node186 : Fork := .ask 136 (fun _ => node185)
noncomputable def node187 : Fork := .ask 5 (fun t => if t == (73, 277, 115) then node178 else node186)
noncomputable def node188 : Fork := .ask 54 (fun _ => node187)
noncomputable def node189 : Fork := .ask 115 (fun _ => node188)
noncomputable def node190 : Fork := .ask 51 (fun t => if t == (603, 98, 239) then node145 else node189)
noncomputable def node191 : Fork := .ask 65 (fun _ => node190)
noncomputable def node192 : Fork := .ask 34 (fun t => if t == (351, 130, 130) then node123 else node191)
noncomputable def node193 : Fork := .ask 140 (fun _ => node192)
noncomputable def node194 : Fork := .ask 4 (fun _ => .done)
noncomputable def node195 : Fork := .ask 43 (fun _ => node194)
noncomputable def node196 : Fork := .ask 8 (fun _ => node195)
noncomputable def node197 : Fork := .ask 32 (fun _ => node196)
noncomputable def node198 : Fork := .ask 48 (fun _ => node197)
noncomputable def node199 : Fork := .ask 78 (fun _ => node198)
noncomputable def node200 : Fork := .ask 25 (fun _ => node199)
noncomputable def node201 : Fork := .ask 85 (fun _ => node200)
noncomputable def node202 : Fork := .ask 136 (fun _ => node201)
noncomputable def node203 : Fork := .ask 76 (fun _ => node202)
noncomputable def node204 : Fork := .ask 68 (fun _ => node203)
noncomputable def node205 : Fork := .ask 36 (fun _ => .done)
noncomputable def node206 : Fork := .ask 4 (fun _ => node205)
noncomputable def node207 : Fork := .ask 45 (fun _ => node206)
noncomputable def node208 : Fork := .ask 25 (fun _ => node207)
noncomputable def node209 : Fork := .ask 24 (fun t => if t == (263, 72, 110) then node204 else node208)
noncomputable def node210 : Fork := .ask 142 (fun _ => node209)
noncomputable def node211 : Fork := .ask 51 (fun _ => node210)
noncomputable def node212 : Fork := .ask 47 (fun _ => node211)
noncomputable def node213 : Fork := .ask 28 (fun _ => node212)
noncomputable def node214 : Fork := .ask 96 (fun _ => node213)
noncomputable def node215 : Fork := .ask 126 (fun _ => node214)
noncomputable def node216 : Fork := .ask 12 (fun t => if t == (141, 379, 399) then node193 else node215)
noncomputable def node217 : Fork := .ask 67 (fun _ => node216)
noncomputable def node218 : Fork := .ask 67 (fun _ => .done)
noncomputable def node219 : Fork := .ask 62 (fun _ => node218)
noncomputable def node220 : Fork := .ask 6 (fun t => if t == (78, 103, 104) then node217 else node219)
noncomputable def node221 : Fork := .ask 0 (fun t => if t == (21, 21, 21) then node122 else node220)
noncomputable def node222 : Fork := .ask 125 (fun _ => node221)
noncomputable def node223 : Fork := .ask 75 (fun _ => node222)
noncomputable def node224 : Fork := .ask 52 (fun _ => node223)
noncomputable def node225 : Fork := .ask 158 (fun _ => node224)
noncomputable def node226 : Fork := .ask 122 (fun _ => node225)
noncomputable def node227 : Fork := .ask 145 (fun _ => node226)
noncomputable def node228 : Fork := .ask 98 (fun _ => node227)
noncomputable def node229 : Fork := .ask 58 (fun _ => node228)
noncomputable def node230 : Fork := .ask 37 (fun _ => node229)
noncomputable def node231 : Fork := .ask 18 (fun _ => node230)
noncomputable def tree := node231
noncomputable def pos : ℕ := 0x2b03c000000000000000000000000000000000000000000000000000000031000000001900000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000035000000dc000000006c0000000000000000000000000000980003400000000a400000000002f00000000000002c000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000000000000000000000e000000000000001030000000000000000000000000000000000000a000000000000000000000000000000000000a0000000000000000000001300000000000b40000000000000000000000000000000000000000000d80000000000000000000000000000000000000000000000009c000000000000084000000000000000000000000000000000000000000000000000000000000000000009000044000000000000000000000000000000000000000000000000000000000000150000000000000000001c0401200000000000000000c00000000000000000000000000000000000180000000000000000b800000000000000000000000000000000000000200000000000000001d00000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000002000000000000000000000c00000000000000000000000000000000000000000090000000000000000000000000000000000001400000000002000000000000000602c0000000000000000000000000000000000000000000c8000000000025000000000000000000000002a000000000001c220cc00000000000000000000000000000000000000580000000000340001a000000000008c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def altVal : ℕ := 0x1451a5de8a63a554ee7a08166cb468cbf26c299147394e2293090311175a4ff670354e8be7ae3656535198978693b4608309643078174503f459c70f204014617bd0488c54640858c8986451d9405d1f4eb66109989d97323e2ddb191c0a2285b5ac03110f17f1db2ecca79d5634a382ac13409518398e0b862749f50642638e2d8320d62630658a16058f8f54b8467021a07592377c457220992904d1ba5721de169a3911df27b5fd6e55f694f6415ac8f0e92c8308cd9a8a8fe341ba524c5719cf84032968f3128f45f66a7e86d628dd946561e49f892192b5b23311f4881c7ec310e96e24d5750c14160fb560c6381195bddf6ae686a90f7087044d5b4a8742c12159d9e3e13e28c922f1c35b520258717454f4714c1f9a97a5b37cdd065cec2ea549849c29a029ba591942d1f1c9905441824b2113d3a82f02110148234be2f72a58115658b0754c5413442132249851ae6d140358af40cd4901f9885530e23f3bc8e2562e2018d1e1a77b0b94d1f05a2421410a230f2445612349d5e8d35d9b07e1d5801ee3a0376bd7e5983392094168cd1c8044b588878d992a089ae057726042dbf37e464910c0624e2947f4e613781802f4537623b3f4fa74d633704262d6a78a690fa3167cc0468d580dd661e351e9e6775085700d30c5509e5e22e5d1044b9b2060b0ae495ea1de5c3e45931c404c9a19541a389b5045921bd8439e3487d5049889405770a994675ff5225f994de894e1434f59b46b5293c738d84b16286c567910740186701f74cc7698c460191e279120f4285180226a014ddc50ed529986c14448794a81248f3b5a22d412305bb75cc2132278242b5ed0e2cd792c4cf1918285ccb5c082394e6368e489a676e13f2a5c16319394954080f08294d3dc6a0e45f35d7282c09935e35d4684da0f29e20171855fe2b509303f1956f0b8874229111507cc90046793c1b6d9bd6b5cd51d2e2b06396d71861741eca049dc44adf66dd066913813a164a5a00916060d786655d5ce2817a15849289be1c6a12372caa338432896c03dc8040b67f81d054365f00e5391b13c16569da0d15e9900c02df4750916f80736c00
noncomputable def altInv : ℕ := 0x1fe0958330ced495ce419ac1f0a1324092c62d61d22328f23c0e610dd36096e7c9c837d8897c75726331351a19e5d5e9275913189d1e98453921485f55b55a2a805e34426c7ba187ea523f0d677e37412065c1528296b171dd9b42a2407d31dc58ee5e5646035529154242ee4d71041214340a163458277fdd518a13822091a47123d267f0ec492403fd8429939330177aa1f6f5cd5693b2d03a83806635ec7e54a8f5387ad4d94ce863e6986cfa274b9199077c1156ba6e3e5238780c8b11124cfe4e8054360f6558c758bf1222b0856f5f81a909d72903c669a91e0b54800312857251da7a47b0e44b37161639c28a13c4d562125e46b5ab64023539ef79c37994983803240da03365799dde0b62f62e05160ce1d8da8d63980a1254077425cb81d2a3f4b6178d80bc8680d141753473c132353f2282e3413d194400ac6a108836bdba6641c88d0896549685335b1fb430bc508307a00a0b0f76980d945b36e21a9ac74560a2850d4650111c192800c1764cb11ca99c17c6dc5b5a1601e99e5e0c09325545c36294639414b2cce15a45a5c4464acbd0eda50cc260f4d33a51d089bf68998700ae8d193041016c24b96a4314a4569cac50d746a88c3151c485468b8f82e0387963c57615344b7961dc43c596d10e3959f1bde6311d074944880725566a2658a8c1777893735c802047e82cdd319b147cc87290b0047f4a0be1ad5f4015c4fa1959ddb2201f4b9c12121c1416538db27625b3d492255029925444d9b87589530568a41825e6622de1225a3578ea70c4585c201e49c18585465f56741d8103e718ad5018698ca77da369399754d306e59c0125c26954505453c625349f77c5fd8e179928829a151461918c57f0fcfb71d4f39cb25a9a49812d659a8365f3730a03086e9bc6413a4f60487112108f97b1b0298c85f8912f391b57e0ba3d23a4497327d4703c357d0913b9d126c9e7b4b05b6210790a3bce2911052ae4128dbb1b5574d8149580b4c9d46f1e05da11600eb238cf988aa3ce0c924315c8545987314647059be130de8351b9180e055b68589636c1906c123d80801e261a175008af8fd2c888a813c00
noncomputable def altP : ℕ := 0x9c97438631e587036508c4599f52791b8a02c5ccd808d9e6f6041b97e7d9a93051e4321b1b5e4458557223662cdc269080e4255844d294e9854736ae3b44d99181ee6a9015d64e35d534ddc51045719890120ae1c12a33d8d2dd8f6dc7d500b382c682d268638a29bc2b4b4db489d74b9e65c6188a8263c46117c85640e623db5080b66b90f4accd43a108bcba95631845f70f99a8ba656b49b7f626711ac0cc45441040a66391d94174c03c2162ed5b78ce44d0fc5a5cc53040320f231506616243d1860ed46338e29516e1113b99a2714597784934f24369096369c1151da2c15715a707cda33e4f6915416894480094628f35c95c079cb5dd89538b17ec22528d47c16c661568c03f4d5476f0a419c998f8aa8855064419235b01605c3fdf21283d0dcd05e45385cd56d8863dc242281b5225a95d558fdd08e51d4e57d6a1954ea46789ba2b634544c7450a90717a81536408836215e6fdcf4726a30a4c38e5e9294b2ac349b9d34564d9b16b25dde87d4f989d1708bd3d4e06ccbc6081d64d876ecef97cea575d50bd2160cbf460cb774eb880af982358787a4f5f90c475401a1648798cd383490b5956a30dd250c5b671af76c741c98458e032f8e767c7c498ca1ad9680a3c6e07b81ce5231c75c23a5b6589212327cc64ce2937e1a7fc800b5296e6537ae082b24b260211dc7e47c8112d072993e10a4169c8882a06849fa0a22534cb5211528c87f1bdc9804a11c4fa36465375b41a5248ad17991b16c8892485e22d253b1a08649559ca0911030c9ce4453f7a12f765fe5e0a35501f1e17c971ea8e1644341a3f9dc468b8838e12c8fd84dc6426507a5fc29df17b46c09e595686a18d769b4828261d925e0514e84c59b0e96211c4642a0c5809d7b2234154d5eced8503c3584e21dbe37a0d5a2673edcd560cc9a5df901494a0c975a2c125741420f6016f13e22244ee4b1e770c76465c0945f80c1ca9095f96dd85fc2a564b949c5a8de4f606562a1f4448593e23d94a2d9ae61675207bc436942e1488e34530698620d532131d41900c0280705406004050441804c0200c09040170340e048080100f0501602c00
noncomputable def oldMatch : ℕ := 0x1c343249420625d0cd0000936a2491ca4380605ddc67c4001c4b51a5b21558a66e603a0f94ac2a24d465b1a31f22145df878800341e60d23f3615d7d041918000a0b66761109e4f00143261496e46725226749db65c750e9897411d0920d88a1647186508b9135715a443404530013d4cde16720c5a00072958645216150f7045c9590e762442763e2194b67e410008a5e417370060963a2fdb198a3220e2a935bb2884a160000e4a92f528085811ddfe3001a2cd1f8dc005fc0034dbe014001757b4023b90032515136f10b345517cd535500c19a18179402943700dfa4c119409cc974b8000f72dd67504c557c236d965804ae0b60697dc75566d3502e87e081e1378b4ac9b1ed1ecbc511ff0be48460e1571800020e32d5e04cc17f0e96d5967514c1da097444b0f1a4232271212e14a524f9e0978578cdea3ec46715870020f754004d9c40b1820d80a60c804ca578a07e205f95d4f1194333481112639221cd8d47f001888bc595e80d5f4970f4845a83b4486a9a49c414dd35c2274c387c8a71c08922c9594c92098004287453d2c5cdbd2b5ce040c6320e3725ac8f49a310f50000077c7a4b56d7b947100427221246ddd78d5711d8486c301692f879768ac2b16c1c5988218e0281cbe5ca2c3aa6599e0333cde468b06561447a4b63559185fb07d9a21cf663e4549e58419ab90dad86a3472c3e244e773e0028d6e0057e00259115ec7ac6f2acdb6307226df05689e9c22e1ad044e53b440fc590004a4ee3901d2a91663a3c2be6b3d0d9080186800056d70309d75ac96558b22a12694400854e2491d679050238ef0018b521e9011222ea503fc00281ef548564c5de58dda1e5c279d25956233ae4c3ce5a6a4004f2197960b69a5c8724e41d94150513e935648686de290a4ec1314e355dc3f8f2078bb3c00f31e4a1b9117a1b06fc00330e6540ed435201921d67a6a13c1469daa8e14d695784fd98240c902db48c534328b4582170c57c1b1a21387d40daf764168c2662141b064df584b117c6d4a9626ea250fd1429a64811387d99935873684a13f407056630208f7f44495109009b84540e881b34e8120d400
noncomputable def altT (x : T) := vec (rd altVal (num x))
noncomputable def alt (X : M) := mat (altT (en X))
noncomputable def copy (F : M → M) (i : ℕ) := triple F (mat (row i))
noncomputable def seenTest (i j : ℕ) :=
  let x := row i
  let y := ft (row j)
  let p := num (mulT x y)
  let r : Triple := (num x,num y,p)
  !(bit prodMask p) ||
    ((menu i).contains r && (menu (56+j)).contains r && (menu (112+rd pos p)).contains r)

theorem incidences (i j : Fin 56) : seenTest i j=true := by
  have h : (List.range 56).all (fun i => (List.range 56).all (seenTest i)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
    j.val (List.mem_range.mpr j.isLt)

theorem accepted : check menu (copy f) (copy alt) tree [] = true := by decide +kernel
end
end Repair
