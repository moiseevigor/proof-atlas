import SE2Conjugate.ProjectionRolle

/-! Exact polynomial verification of the first-sheet fold certificate.
The 216 entries come from data/open_sheet_q_certificate.json, canonical table
SHA-256 7e9fabf7222f14241bdddac533363cdb9ec5e13f1a2175814af6fcdbfd32950c.
Each coefficient below incorporates its three binomial factors and a common
factor 105. The layer identities and the final reduction are proved by ring
normalization. No computed Python assertion is imported as a Lean premise. -/
noncomputable section
namespace SE2Fold
open Set
set_option maxHeartbeats 3000000


private def S00 (x t y : ℝ) :=
  315*x^3*t^3*y*(1-x)^2*(1-t)*(1-y)^2 +
  840*x^3*t^3*y^2*(1-x)^2*(1-t)*(1-y) +
  315*x^3*t^4*y*(1-x)^2*(1-y)^2 +
  525*x^3*t^4*y^2*(1-x)^2*(1-y) +
  168*x^4*t^3*y*(1-x)*(1-t)*(1-y)^2 +
  168*x^4*t^3*y^2*(1-x)*(1-t)*(1-y) +
  84*x^4*t^4*y*(1-x)*(1-y)^2 +
  399*x^4*t^4*y^2*(1-x)*(1-y)

private theorem S00_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<S00 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold S00; positivity

private theorem S00_expand (x t y : ℝ) : S00 x t y = (x*(x*(x*((t*(t*(t*((y*(315+y*(210+y*-525)))+t*(y*(y*(-315+y*315)))))))+x*((t*(t*(t*((y*(-462+y*(-588+y*1050)))+t*(y*(-84+y*(1029+y*-945)))))))+x*(t*(t*(t*((y*(147+y*(378+y*-525)))+t*(y*(84+y*(-714+y*630)))))))))))) := by
  unfold S00; ring

private def S01 (x t y : ℝ) :=
  525*x^2*t^2*y^2*(1-x)^3*(1-t)^2*(1-y) +
  364*x^2*t^3*y^2*(1-x)^3*(1-t)*(1-y) +
  882*x^3*t^2*y^2*(1-x)^2*(1-t)^2*(1-y) +
  210*x^3*t^2*y^3*(1-x)^2*(1-t)^2 +
  627*x^3*t^3*y*(1-x)^2*(1-t)*(1-y)^2 +
  2265*x^3*t^3*y^2*(1-x)^2*(1-t)*(1-y) +
  357*x^3*t^4*y*(1-x)^2*(1-y)^2 +
  1008*x^3*t^4*y^2*(1-x)^2*(1-y) +
  210*x^4*t^2*y^2*(1-x)*(1-t)^2*(1-y) +
  210*x^4*t^2*y^3*(1-x)*(1-t)^2 +
  741*x^4*t^3*y*(1-x)*(1-t)*(1-y)^2 +
  2106*x^4*t^3*y^2*(1-x)*(1-t)*(1-y) +
  1050*x^4*t^3*y^3*(1-x)*(1-t) +
  630*x^4*t^4*y^2*(1-x)*(1-y)

private theorem S01_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<S01 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold S01; positivity

private theorem S01_expand (x t y : ℝ) : S01 x t y = (x*(x*((t*(t*((y*(y*(525+y*-525)))+t*((y*(y*(-686+y*686)))+t*(y*(y*(161+y*-161)))))))+x*((t*(t*((y*(y*(-693+y*903)))+t*((y*(627+y*(1305+y*-2352)))+t*(y*(-270+y*(-318+y*798)))))))+x*((t*(t*((y*(y*(21+y*-231)))+t*((y*(-513+y*(-348+y*2331)))+t*(y*(-201+y*(369+y*-1428)))))))+x*(t*(t*((y*(y*(147+y*-147)))+t*((y*(-114+y*(-271+y*-665)))+t*(y*(471+y*(-212+y*791)))))))))))) := by
  unfold S01; ring

private def S02 (x t y : ℝ) :=
  266*x*t^2*y*(1-x)^4*(1-t)^2*(1-y)^2 +
  371*x*t^3*y*(1-x)^4*(1-t)*(1-y)^2 +
  105*x*t^4*y*(1-x)^4*(1-y)^2 +
  210*x^2*t*y^2*(1-x)^3*(1-t)^3*(1-y) +
  217*x^2*t^2*y*(1-x)^3*(1-t)^2*(1-y)^2 +
  371*x^2*t^2*y^2*(1-x)^3*(1-t)^2*(1-y) +
  217*x^2*t^3*y*(1-x)^3*(1-t)*(1-y)^2 +
  273*x^3*t*y^2*(1-x)^2*(1-t)^3*(1-y) +
  98*x^3*t^2*y*(1-x)^2*(1-t)^2*(1-y)^2 +
  161*x^3*t^2*y^2*(1-x)^2*(1-t)^2*(1-y) +
  210*x^3*t^2*y^3*(1-x)^2*(1-t)^2 +
  641*x^3*t^3*y*(1-x)^2*(1-t)*(1-y)^2 +
  273*x^3*t^4*y*(1-x)^2*(1-y)^2 +
  63*x^4*t*y^2*(1-x)*(1-t)^3*(1-y) +
  210*x^4*t^2*y^3*(1-x)*(1-t)^2 +
  678*x^4*t^3*y*(1-x)*(1-t)*(1-y)^2 +
  1434*x^4*t^3*y^2*(1-x)*(1-t)*(1-y) +
  1050*x^4*t^3*y^3*(1-x)*(1-t) +
  21*x^4*t^4*y*(1-x)*(1-y)^2

private theorem S02_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<S02 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold S02; positivity

private theorem S02_expand (x t y : ℝ) : S02 x t y = (x*((t*(t*((y*(266+y*(-532+y*266)))+t*(y*(-161+y*(322+y*-161))))))+x*((t*((y*(y*(210+y*-210)))+t*((y*(-847+y*(1435+y*-588)))+t*((y*(427+y*(-966+y*539)))+t*(y*(y*(161+y*-161)))))))+x*((t*((y*(y*(-357+y*357)))+t*((y*(1043+y*(-1967+y*1134)))+t*((y*(130+y*(573+y*-1123)))+t*(y*(-270+y*(-55+y*535)))))))+x*((t*((y*(y*(147+y*-147)))+t*((y*(-609+y*(1568+y*-1169)))+t*((y*(-219+y*(731+y*958)))+t*(y*(-117+y*(-556+y*-587)))))))+x*(t*(t*((y*(147+y*(-504+y*357)))+t*((y*(-177+y*(-660+y*-213)))+t*(y*(387+y*(450+y*213)))))))))))) := by
  unfold S02; ring

private def S03 (x t y : ℝ) :=
  105*t*y*(1-x)^5*(1-t)^3*(1-y)^2 +
  315*t^2*y*(1-x)^5*(1-t)^2*(1-y)^2 +
  315*t^3*y*(1-x)^5*(1-t)*(1-y)^2 +
  105*t^4*y*(1-x)^5*(1-y)^2 +
  3*x*t*y*(1-x)^4*(1-t)^3*(1-y)^2 +
  230*x*t^2*y*(1-x)^4*(1-t)^2*(1-y)^2 +
  290*x*t^3*y*(1-x)^4*(1-t)*(1-y)^2 +
  63*x*t^4*y*(1-x)^4*(1-y)^2 +
  77*x^2*t^2*y^2*(1-x)^3*(1-t)^2*(1-y) +
  182*x^2*t^3*y^2*(1-x)^3*(1-t)*(1-y) +
  63*x^2*t^4*y^2*(1-x)^3*(1-y) +
  264*x^3*t*y*(1-x)^2*(1-t)^3*(1-y)^2 +
  525*x^3*t*y^2*(1-x)^2*(1-t)^3*(1-y) +
  96*x^3*t^2*y*(1-x)^2*(1-t)^2*(1-y)^2 +
  1198*x^3*t^2*y^2*(1-x)^2*(1-t)^2*(1-y) +
  1681*x^3*t^3*y^2*(1-x)^2*(1-t)*(1-y) +
  168*x^3*t^4*y*(1-x)^2*(1-y)^2 +
  966*x^3*t^4*y^2*(1-x)^2*(1-y) +
  162*x^4*t*y*(1-x)*(1-t)^3*(1-y)^2 +
  840*x^4*t*y^2*(1-x)*(1-t)^3*(1-y) +
  272*x^4*t^2*y*(1-x)*(1-t)^2*(1-y)^2 +
  2804*x^4*t^2*y^2*(1-x)*(1-t)^2*(1-y) +
  110*x^4*t^3*y*(1-x)*(1-t)*(1-y)^2 +
  3140*x^4*t^3*y^2*(1-x)*(1-t)*(1-y) +
  1176*x^4*t^4*y^2*(1-x)*(1-y) +
  315*x^5*t*y^2*(1-t)^3*(1-y) +
  945*x^5*t^2*y^2*(1-t)^2*(1-y) +
  945*x^5*t^3*y^2*(1-t)*(1-y) +
  315*x^5*t^4*y^2*(1-y)

private theorem S03_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<S03 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold S03; positivity

private theorem S03_expand (x t y : ℝ) : S03 x t y = ((t*(y*(105+y*(-210+y*105))))+x*((t*((y*(-522+y*(1044+y*-522)))+t*((y*(221+y*(-442+y*221)))+t*(y*(-161+y*(322+y*-161))))))+x*((t*((y*(1038+y*(-2076+y*1038)))+t*((y*(-884+y*(1845+y*-961)))+t*((y*(644+y*(-1260+y*616)))+t*(y*(y*(-42+y*42)))))))+x*((t*((y*(-768+y*(2061+y*-1293)))+t*((y*(630+y*(-1868+y*1238)))+t*((y*(-366+y*(1508+y*-1142)))+t*(y*(y*(84+y*-84)))))))+x*((t*((y*(147+y*(-504+y*357)))+t*((y*(294+y*(681+y*-975)))+t*((y*(-504+y*(-576+y*1080)))+t*(y*(y*(-42+y*42)))))))+x*(t*(t*((y*(-261+y*(-216+y*477)))+t*(y*(387+y*(6+y*-393))))))))))) := by
  unfold S03; ring

private def S04 (x t y : ℝ) :=
  87*x*t*y*(1-x)^4*(1-t)^3*(1-y)^2 +
  210*x*t*y^2*(1-x)^4*(1-t)^3*(1-y) +
  132*x*t^2*y*(1-x)^4*(1-t)^2*(1-y)^2 +
  420*x*t^2*y^2*(1-x)^4*(1-t)^2*(1-y) +
  45*x*t^3*y*(1-x)^4*(1-t)*(1-y)^2 +
  210*x*t^3*y^2*(1-x)^4*(1-t)*(1-y) +
  84*x^2*t*y^2*(1-x)^3*(1-t)^3*(1-y) +
  483*x^2*t^2*y^2*(1-x)^3*(1-t)^2*(1-y) +
  126*x^2*t^3*y*(1-x)^3*(1-t)*(1-y)^2 +
  756*x^2*t^3*y^2*(1-x)^3*(1-t)*(1-y) +
  126*x^2*t^4*y*(1-x)^3*(1-y)^2 +
  357*x^2*t^4*y^2*(1-x)^3*(1-y) +
  276*x^3*t*y^2*(1-x)^2*(1-t)^3*(1-y) +
  1140*x^3*t^2*y^2*(1-x)^2*(1-t)^2*(1-y) +
  126*x^3*t^3*y*(1-x)^2*(1-t)*(1-y)^2 +
  1536*x^3*t^3*y^2*(1-x)^2*(1-t)*(1-y) +
  126*x^3*t^4*y*(1-x)^2*(1-y)^2 +
  672*x^3*t^4*y^2*(1-x)^2*(1-y) +
  87*x^4*t*y*(1-x)*(1-t)^3*(1-y)^2 +
  402*x^4*t*y^2*(1-x)*(1-t)^3*(1-y) +
  132*x^4*t^2*y*(1-x)*(1-t)^2*(1-y)^2 +
  1077*x^4*t^2*y^2*(1-x)*(1-t)^2*(1-y) +
  45*x^4*t^3*y*(1-x)*(1-t)*(1-y)^2 +
  990*x^4*t^3*y^2*(1-x)*(1-t)*(1-y) +
  315*x^4*t^4*y^2*(1-x)*(1-y)

private theorem S04_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<S04 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold S04; positivity

private theorem S04_expand (x t y : ℝ) : S04 x t y = (x*((t*((y*(87+y*(36+y*-123)))+t*((y*(-129+y*(48+y*81)))+t*(y*(42+y*(-84+y*42))))))+x*((t*((y*(-348+y*(-60+y*408)))+t*((y*(516+y*(39+y*-555)))+t*(y*(-42+y*(126+y*-84))))))+x*((t*((y*(522+y*(240+y*-762)))+t*((y*(-774+y*(-93+y*867)))+t*(y*(y*(-42+y*42))))))+x*(t*((y*(-261+y*(-216+y*477)))+t*(y*(387+y*(6+y*-393))))))))) := by
  unfold S04; ring

private def SB0 (x t y : ℝ) :=
  315*x*t*(1-x)^2*(1-t)*(1-y) +
  315*x*t^2*(1-x)^2*(1-y) +
  168*x^2*t*(1-x)*(1-t)*(1-y) +
  105*x^2*t*y*(1-x)*(1-t) +
  84*x^2*t^2*(1-x)*(1-y) +
  105*x^2*t^2*y*(1-x)

private theorem SB0_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<SB0 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold SB0; positivity

private theorem SB0_expand (x t y : ℝ) : SB0 x t y = (x*((t*(315+y*-315))+x*((t*((-462+y*567)+t*(-84+y*84)))+x*(t*((147+y*-252)+t*(84+y*-84)))))) := by
  unfold SB0; ring

private def SB1 (x t y : ℝ) :=
  420*(1-x)^3*(1-t)^2*(1-y) +
  105*y*(1-x)^3*(1-t)^2 +
  630*t*(1-x)^3*(1-t)*(1-y) +
  210*t*y*(1-x)^3*(1-t) +
  210*t^2*(1-x)^3*(1-y) +
  105*t^2*y*(1-x)^3 +
  840*x*(1-x)^2*(1-t)^2*(1-y) +
  525*x*y*(1-x)^2*(1-t)^2 +
  1887*x*t*(1-x)^2*(1-t)*(1-y) +
  630*x*t*y*(1-x)^2*(1-t) +
  777*x*t^2*(1-x)^2*(1-y) +
  315*x*t^2*y*(1-x)^2 +
  420*x^2*(1-x)*(1-t)^2*(1-y) +
  420*x^2*y*(1-x)*(1-t)^2 +
  1833*x^2*t*(1-x)*(1-t)*(1-y) +
  1470*x^2*t*y*(1-x)*(1-t) +
  756*x^2*t^2*(1-x)*(1-y) +
  210*x^2*t^2*y*(1-x) +
  315*x^3*t*(1-t)*(1-y) +
  315*x^3*t^2*(1-y)

private theorem SB1_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<SB1 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold SB1; positivity

private theorem SB1_expand (x t y : ℝ) : SB1 x t y = (((420+y*-315)+t*(-210+y*210))+x*(((-420+y*630)+t*((837+y*-1257)+t*(-270+y*480)))+x*(((y*-315)+t*((-51+y*1521)+t*(-117+y*-1143)))+x*(t*((-261+y*-789)+t*(387+y*663)))))) := by
  unfold SB1; ring

private def SZ0 (x t y : ℝ) :=
  630*x^2*t^2*y*(1-x)*(1-t)*(1-y) +
  105*x^2*t^2*y^2*(1-x)*(1-t) +
  315*x^2*t^3*y*(1-x)*(1-y) +
  105*x^2*t^3*y^2*(1-x) +
  315*x^3*t^3*y*(1-y)

private theorem SZ0_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<SZ0 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold SZ0; positivity

private theorem SZ0_expand (x t y : ℝ) : SZ0 x t y = (x*(x*((t*(t*((y*(630+y*-525))+t*(y*(-315+y*315)))))+x*(t*(t*((y*(-630+y*525))+t*(y*(630+y*-630)))))))) := by
  unfold SZ0; ring

private def SZ1 (x t y : ℝ) :=
  315*x*t*y*(1-x)^2*(1-t)^2*(1-y) +
  315*x*t*y^2*(1-x)^2*(1-t)^2 +
  364*x*t^2*y*(1-x)^2*(1-t)*(1-y) +
  735*x*t^2*y^2*(1-x)^2*(1-t) +
  210*x*t^3*y*(1-x)^2*(1-y) +
  420*x*t^3*y^2*(1-x)^2 +
  462*x^2*t*y*(1-x)*(1-t)^2*(1-y) +
  315*x^2*t*y^2*(1-x)*(1-t)^2 +
  1428*x^2*t^2*y*(1-x)*(1-t)*(1-y) +
  840*x^2*t^2*y^2*(1-x)*(1-t) +
  651*x^2*t^3*y*(1-x)*(1-y) +
  525*x^2*t^3*y^2*(1-x) +
  315*x^3*t^3*y*(1-y)

private theorem SZ1_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<SZ1 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold SZ1; positivity

private theorem SZ1_expand (x t y : ℝ) : SZ1 x t y = (x*((t*((y*315)+t*((y*(-266+y*371))+t*(y*(161+y*-161)))))+x*((t*((y*(-168+y*-147))+t*((y*(1036+y*-1036))+t*(y*(-637+y*637)))))+x*(t*((y*(-147+y*147))+t*((y*(-770+y*665))+t*(y*(791+y*-791)))))))) := by
  unfold SZ1; ring

private def SZ2 (x t y : ℝ) :=
  315*y^2*(1-x)^3*(1-t)^3 +
  105*t*y*(1-x)^3*(1-t)^2*(1-y) +
  945*t*y^2*(1-x)^3*(1-t)^2 +
  210*t^2*y*(1-x)^3*(1-t)*(1-y) +
  945*t^2*y^2*(1-x)^3*(1-t) +
  105*t^3*y*(1-x)^3*(1-y) +
  315*t^3*y^2*(1-x)^3 +
  630*x*y^2*(1-x)^2*(1-t)^3 +
  2205*x*t*y^2*(1-x)^2*(1-t)^2 +
  259*x*t^2*y*(1-x)^2*(1-t)*(1-y) +
  2520*x*t^2*y^2*(1-x)^2*(1-t) +
  420*x*t^3*y*(1-x)^2*(1-y) +
  945*x*t^3*y^2*(1-x)^2 +
  315*x^2*y^2*(1-x)*(1-t)^3 +
  462*x^2*t*(1-x)*(1-t)^2*(1-y)^2 +
  1575*x^2*t*y^2*(1-x)*(1-t)^2 +
  1008*x^2*t^2*(1-x)*(1-t)*(1-y)^2 +
  556*x^2*t^2*y*(1-x)*(1-t)*(1-y) +
  2205*x^2*t^2*y^2*(1-x)*(1-t) +
  546*x^2*t^3*(1-x)*(1-y)^2 +
  504*x^2*t^3*y*(1-x)*(1-y) +
  945*x^2*t^3*y^2*(1-x) +
  315*x^3*t*(1-t)^2*(1-y)^2 +
  315*x^3*t*y*(1-t)^2*(1-y) +
  315*x^3*t*y^2*(1-t)^2 +
  630*x^3*t^2*(1-t)*(1-y)^2 +
  630*x^3*t^2*y*(1-t)*(1-y) +
  630*x^3*t^2*y^2*(1-t) +
  315*x^3*t^3*(1-y)^2 +
  315*x^3*t^3*y*(1-y) +
  315*x^3*t^3*y^2

private theorem SZ2_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<SZ2 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold SZ2; positivity

private theorem SZ2_expand (x t y : ℝ) : SZ2 x t y = (((y*(y*315))+t*(y*(105+y*-105)))+x*(((y*(y*-315))+t*((y*(-315+y*630))+t*((y*(259+y*-259))+t*(y*(161+y*-161)))))+x*((t*((462+y*(-609+y*147))+t*((84+y*(-130+y*46))+t*(y*(-374+y*374)))))+x*(t*((-147+y*(504+y*-357))+t*((-84+y*(-129+y*213))+t*(y*(213+y*-213)))))))) := by
  unfold SZ2; ring

private def SZ3 (x t y : ℝ) :=
  315*y*(1-x)^3*(1-t)^3*(1-y) +
  315*y^2*(1-x)^3*(1-t)^3 +
  210*t*(1-x)^3*(1-t)^2*(1-y)^2 +
  1155*t*y*(1-x)^3*(1-t)^2*(1-y) +
  945*t*y^2*(1-x)^3*(1-t)^2 +
  420*t^2*(1-x)^3*(1-t)*(1-y)^2 +
  1365*t^2*y*(1-x)^3*(1-t)*(1-y) +
  945*t^2*y^2*(1-x)^3*(1-t) +
  210*t^3*(1-x)^3*(1-y)^2 +
  525*t^3*y*(1-x)^3*(1-y) +
  315*t^3*y^2*(1-x)^3 +
  315*x*(1-x)^2*(1-t)^3*(1-y)^2 +
  1260*x*y*(1-x)^2*(1-t)^3*(1-y) +
  945*x*y^2*(1-x)^2*(1-t)^3 +
  738*x*t*(1-x)^2*(1-t)^2*(1-y)^2 +
  3696*x*t*y*(1-x)^2*(1-t)^2*(1-y) +
  2835*x*t*y^2*(1-x)^2*(1-t)^2 +
  801*x*t^2*(1-x)^2*(1-t)*(1-y)^2 +
  3801*x*t^2*y*(1-x)^2*(1-t)*(1-y) +
  2835*x*t^2*y^2*(1-x)^2*(1-t) +
  378*x*t^3*(1-x)^2*(1-y)^2 +
  1323*x*t^3*y*(1-x)^2*(1-y) +
  945*x*t^3*y^2*(1-x)^2 +
  630*x^2*(1-x)*(1-t)^3*(1-y)^2 +
  1575*x^2*y*(1-x)*(1-t)^3*(1-y) +
  945*x^2*y^2*(1-x)*(1-t)^3 +
  897*x^2*t*(1-x)*(1-t)^2*(1-y)^2 +
  3693*x^2*t*y*(1-x)*(1-t)^2*(1-y) +
  2835*x^2*t*y^2*(1-x)*(1-t)^2 +
  561*x^2*t^2*(1-x)*(1-t)*(1-y)^2 +
  3630*x^2*t^2*y*(1-x)*(1-t)*(1-y) +
  2835*x^2*t^2*y^2*(1-x)*(1-t) +
  294*x^2*t^3*(1-x)*(1-y)^2 +
  1470*x^2*t^3*y*(1-x)*(1-y) +
  945*x^2*t^3*y^2*(1-x) +
  315*x^3*(1-t)^3*(1-y)^2 +
  630*x^3*y*(1-t)^3*(1-y) +
  315*x^3*y^2*(1-t)^3 +
  630*x^3*t*(1-t)^2*(1-y)^2 +
  1890*x^3*t*y*(1-t)^2*(1-y) +
  945*x^3*t*y^2*(1-t)^2 +
  315*x^3*t^2*(1-t)*(1-y)^2 +
  1890*x^3*t^2*y*(1-t)*(1-y) +
  945*x^3*t^2*y^2*(1-t) +
  630*x^3*t^3*y*(1-y) +
  315*x^3*t^3*y^2

private theorem SZ3_pos {x t y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 0<SZ3 x t y := by
  have := hx.1; have := ht.1; have := hy.1
  have := sub_pos.mpr hx.2; have := sub_pos.mpr ht.2; have := sub_pos.mpr hy.2
  unfold SZ3; positivity

private theorem SZ3_expand (x t y : ℝ) : SZ3 x t y = (((y*315)+t*(210+y*-210))+x*(((315+y*-315)+t*((-837+y*(960+y*-123))+t*((270+y*(-351+y*81))+t*(y*(-42+y*42)))))+x*((t*((51+y*(-336+y*285))+t*((117+y*(357+y*-474))+t*(y*(42+y*-42)))))+x*(t*((261+y*(216+y*-477))+t*(-387+y*(-6+y*393))))))) := by
  unfold SZ3; ring

private def part0 (x t y : ℝ) := -1*x^3*t^3*y^2 + x^4*t^3*y^2

private theorem layer0 (x t y : ℝ) : 105*part0 x t y= S00 x t y + (1-y)*(0) + (y-y^2)*(0) - x^2*t^2*y*(0) - x^2*t^2*y*(SB0 x t y) + (1-y*(1-x))*(0) - y*(1-x)*x*t*(SZ0 x t y) := by
  simp only [S00_expand, SB0_expand, SZ0_expand,part0]; ring

private def part1 (x t y : ℝ) := 2*x^2*t^2*y - 6*x^2*t^2*y^2 - 1*x^2*t^3*y - 2*x^3*t^2*y + 9*x^3*t^2*y^2 + x^3*t^3*y - 3*x^4*t^2*y^2

private theorem layer1 (x t y : ℝ) : 105*part1 x t y= S01 x t y + (1-y)*(0) + (y-y^2)*(0) - x^2*t^2*y*(SB0 x t y) - x^2*t^2*y*(SB1 x t y) + (1-y*(1-x))*(SZ0 x t y) - y*(1-x)*x*t*(SZ1 x t y) := by
  simp only [S01_expand, SB0_expand, SB1_expand, SZ0_expand, SZ1_expand,part1]; ring

private def part2 (x t y : ℝ) := 6*x*t*y - 9*x*t*y^2 - 6*x^2*t*y + 15*x^2*t*y^2 - 3*x^2*t^2*y - 6*x^3*t*y^2 + 3*x^3*t^2*y

private theorem layer2 (x t y : ℝ) : 105*part2 x t y= S02 x t y + (1-y)*(0) + (y-y^2)*(SB0 x t y) - x^2*t^2*y*(SB1 x t y) - x^2*t^2*y*(0) + (1-y*(1-x))*(SZ1 x t y) - y*(1-x)*x*t*(SZ2 x t y) := by
  simp only [S02_expand, SB0_expand, SB1_expand, SZ1_expand, SZ2_expand,part2]; ring

private def part3 (x t y : ℝ) := 4*y - 4*y^2 - 4*x*y + 7*x*y^2 + 3*x*t - 6*x*t*y - 3*x^2*y^2 + 6*x^2*t*y

private theorem layer3 (x t y : ℝ) : 105*part3 x t y= S03 x t y + (1-y)*(SB0 x t y) + (y-y^2)*(SB1 x t y) - x^2*t^2*y*(0) - x^2*t^2*y*(0) + (1-y*(1-x))*(SZ2 x t y) - y*(1-x)*x*t*(SZ3 x t y) := by
  simp only [S03_expand, SB0_expand, SB1_expand, SZ2_expand, SZ3_expand,part3]; ring

private def part4 (x t y : ℝ) := 4 - 4*y - 1*x + 4*x*y

private theorem layer4 (x t y : ℝ) : 105*part4 x t y= S04 x t y + (1-y)*(SB1 x t y) + (y-y^2)*(0) - x^2*t^2*y*(0) - x^2*t^2*y*(0) + (1-y*(1-x))*(SZ3 x t y) - y*(1-x)*x*t*(0) := by
  simp only [S04_expand, SB1_expand, SZ3_expand,part4]; ring

def P (L x t y : ℝ) := (part0 x t y) + L*(part1 x t y) + L^2*(part2 x t y) + L^3*(part3 x t y) + L^4*(part4 x t y)

private def S0 (L x t y : ℝ) := (S00 x t y) + L*(S01 x t y) + L^2*(S02 x t y) + L^3*(S03 x t y) + L^4*(S04 x t y)

private def SB (L x t y : ℝ) := (SB0 x t y) + L*(SB1 x t y)

private def SZ (L x t y : ℝ) := (SZ0 x t y) + L*(SZ1 x t y) + L^2*(SZ2 x t y) + L^3*(SZ3 x t y)

def boxB (L x t y : ℝ) := L^2*(1-y)*(L+y)-(1+L)*x^2*t^2*y
def boxZ (L x t y : ℝ) := L-y*(1-x)*(L+x*t)

theorem certificate_identity (L x t y : ℝ) :
    105*P L x t y=S0 L x t y+boxB L x t y*SB L x t y+boxZ L x t y*SZ L x t y := by
  unfold P S0 boxB SB boxZ SZ
  linear_combination layer0 x t y + L*layer1 x t y + L^2*layer2 x t y + L^3*layer3 x t y + L^4*layer4 x t y

theorem certificate_positive {L x t y : ℝ} (hL : 0<L) (hx : x∈Ioo (0:ℝ) 1)
    (ht : t∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (hB : 0≤boxB L x t y) (hZ : 0≤boxZ L x t y) : 0<P L x t y := by

  have S0p : 0<S0 L x t y := by

    have := S00_pos hx ht hy

    have := S01_pos hx ht hy

    have := S02_pos hx ht hy

    have := S03_pos hx ht hy

    have := S04_pos hx ht hy

    unfold S0; positivity

  have SBp : 0<SB L x t y := by

    have := SB0_pos hx ht hy

    have := SB1_pos hx ht hy

    unfold SB; positivity

  have SZp : 0<SZ L x t y := by

    have := SZ0_pos hx ht hy

    have := SZ1_pos hx ht hy

    have := SZ2_pos hx ht hy

    have := SZ3_pos hx ht hy

    unfold SZ; positivity

  have pos := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg S0p (mul_nonneg hB SBp.le)) (mul_nonneg hZ SZp.le)
  rw [← certificate_identity] at pos; linarith


def Q (a b c s m : ℝ) :=
  -3*b*c + 3*b*c*m - 1*a*c + a*c*m - 6*a*b + 8*a*b*m + 3*a*b*s^2 - 5*a*b*s^2*m - 2*a*b^2*c*m - 1*a*b^3 + a*b^3*s^2*m - 1*a^2*s^2 + a^2*s^2*m + 2*a^2*b*c*m + 3*a^2*b^2 - 8*a^2*b^2*m + 3*a^2*b^2*s^2*m - 1*a^2*b^3*c*m - 3*a^3*b^2*c*m

theorem Q_scale {L x t g s : ℝ} (hL : 0<L) (unit : s^2=1-g^2) :
    Q (g*(1-x)) (g*(1+x*t/L)) (-g) s (1/(1+L)) * L^3*(1+L) =
      g^2*x*P L x t (g^2) := by
  unfold Q P part0 part1 part2 part3 part4
  rw [unit]
  field_simp [hL.ne',show 1+L≠0 by positivity]; ring

end SE2Fold
