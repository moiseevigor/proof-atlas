import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

noncomputable section

namespace SE2Fold.RightFace.ThirdControl

set_option maxHeartbeats 6000000

-- Integer weights absorb the two binomial factors and common denominator 395470674284871882977280000.

def normalizedTarget (r c : ℝ) : ℝ :=
  c*(6*c - 6) + r*(c*(c*(c*(25 - 20*c) - 40) + 33) + r*(c*(c*(c*(c*(c*(128 - 104*c) + 64) - 144) + 101) - 66) + r*(c*(c*(c*(c*(c*(c*(c*(192*c - 628) + 724) - 244) - 242) + 284) - 105) + 54) + r*(c*(c*(c*(c*(c*(c*(c*(c*(c*(304 - 32*c) - 904) + 1232) - 736) - 72) + 406) - 226) + 19) - 6) + r*(c*r*(c*(c*(c*(c*(c*(c*(8*c - 40) + 80) - 80) + 34) + 10) - 18) + 6) + c*(c*(c*(c*(c*(c*(c*(c*(c*(32*c - 176) + 384) - 372) + 36) + 268) - 242) + 51) + 37) - 15) - 3) + 15) - 30) + 30) - 15) + 3

def gapNumerator (r c : ℝ) := (1-r-4*r*c^2)-r*(1-c)*((1-r-4*r*c^2)+2*r*(r+4*c^2-1)*c)

private def lift_m0 (x y : ℝ) : ℝ :=
  -4*x*y^2 + y*(y + 2) + 1

private theorem lift_m0_eq {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    let r := x/(1+x)
    let c := y/(1+y)
    lift_m0 x y = (1+x)^1*(1+y)^2*(1-r-4*r*c^2) := by
  dsimp [lift_m0]
  field_simp [show 1+x≠0 by positivity,show 1+y≠0 by positivity]; ring

private def lift_m1 (x y : ℝ) : ℝ :=
  4*x*y^2 + y*(3*y - 2) - 1

private theorem lift_m1_eq {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    let r := x/(1+x)
    let c := y/(1+y)
    lift_m1 x y = (1+x)^1*(1+y)^2*(r+4*c^2-1) := by
  dsimp [lift_m1]
  field_simp [show 1+x≠0 by positivity,show 1+y≠0 by positivity]; ring

private def lift_gap (x y : ℝ) : ℝ :=
  x*(x*(x*y^3*(-4*y - 12) + y*(y*(y*(-7*y - 15) + 3) + 3)) + y*(y*(y*(-2*y - 1) + 5) + 5) + 1) + y*(y*(y*(y + 4) + 6) + 4) + 1

private theorem lift_gap_eq {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    let r := x/(1+x)
    let c := y/(1+y)
    lift_gap x y = (1+x)^3*(1+y)^4*(gapNumerator r c) := by
  dsimp [lift_gap,gapNumerator]
  field_simp [show 1+x≠0 by positivity,show 1+y≠0 by positivity]; ring

private def lift_target (x y : ℝ) : ℝ :=
  x*(x*(x*(x*(x*(x*y^7*(y*(64*y + 256) + 192) + y^5*(y*(y*(y*(y*(160 - 16*y) + 736) + 528) - 160) - 96)) + y^3*(y*(y*(y*(y*(y*(y*(28 - 56*y) + 440) - 64) - 988) - 600) - 52) + 12)) + y^2*(y*(y*(y*(y*(y*(y*(y*(-69*y - 186) - 304) - 842) - 1282) - 666) + 52) + 110) + 19)) + y*(y*(y*(y*(y*(y*(y*(y*(y*(-31*y - 116) - 211) - 269) - 165) + 143) + 335) + 233) + 72) + 9)) + y*(y*(y*(y*(y*(y*(y*(y*(y*(y + 26) + 140) + 359) + 547) + 559) + 421) + 245) + 104) + 27) + 3) + y*(y*(y*(y*(y*(y*(y*(y*(y*(3*y + 24) + 87) + 192) + 294) + 336) + 294) + 192) + 87) + 24) + 3

private theorem lift_target_eq {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    let r := x/(1+x)
    let c := y/(1+y)
    lift_target x y = (1+x)^6*(1+y)^10*(normalizedTarget r c) := by
  dsimp [lift_target,normalizedTarget]
  field_simp [show 1+x≠0 by positivity,show 1+y≠0 by positivity]; ring

private def weights0 (x y : ℝ) : ℝ :=
  3916431106907149094584320000*x^1*y^5 +
  3431713102264387700323778214000*x^2*y^8 +
  8029217060307551294208632610000*x^2*y^9 +
  1456560824519714649865835706000*x^2*y^10 +
  211341020402714956981223396400*x^2*y^11 +
  7447892255756680169259417600*x^3*y^4 +
  344462882774005590468318244800*x^3*y^6 +
  4929281095124582627841783172800*x^3*y^7 +
  15402492863970576658602484176000*x^3*y^8 +
  7675259872337374407104193379200*x^3*y^9 +
  82392099942256302671330457600*x^4*y^4 +
  363987965346135070845173068800*x^4*y^5 +
  2299009659952041899268498892800*x^4*y^6 +
  7818412954019143622551224019200*x^4*y^7 +
  11144814745396337904491873280000*x^4*y^8 +
  2372824045709231297863680000*x^5*y^3 +
  26089443693272512228515840000*x^5*y^4 +
  70547478952431978743018572800*x^5*y^5 +
  467176371410912491130477875200*x^5*y^6 +
  1894850705716103669530053657600*x^5*y^7 +
  139852641998369990075574988800*x^6*y^7 +
  29619667149000290780389171200*x^6*y^11 +
  557798857393538303262720000*x^8*y^13

private theorem weights0_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights0 x y := by unfold weights0; positivity

private def weights1 (x y : ℝ) : ℝ :=
  10604702539477456527237120000*x^1*y^4 +
  225755112853618166827008000*x^3*y^11 +
  1230353208886268080373760000*x^4*y^2 +
  1615209080065120767427200000*x^4*y^3 +
  56915554947867384115174027200*x^4*y^9 +
  9228884618426691599244864000*x^4*y^10 +
  20125063202496813600399360000*x^5*y^3 +
  34537846483332868515840000*x^5*y^11 +
  1024834839978954350586240000*x^6*y^5 +
  1800638124988485472994304000*x^6*y^10

private theorem weights1_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights1 x y := by unfold weights1; positivity

private def weights2 (x y : ℝ) : ℝ :=
  3823002160606811294880768000*x^1*y^6 +
  13221402548405736600115200000*x^1*y^9 +
  15160656507591714914995200000*x^1*y^10 +
  4783148343066002336114688000*x^1*y^11 +
  162277478404451901915934910400*x^2*y^5 +
  187580293369437270447530985600*x^2*y^6 +
  1364375273718483333242474338800*x^2*y^8 +
  700194814689356611265076836400*x^2*y^9 +
  162252841653954339457321152000*x^2*y^10 +
  4039482403774785462663168000*x^2*y^11 +
  17455265657672034478366080000*x^3*y^3 +
  36839301340417249069695499200*x^3*y^5 +
  2536588670785048352665871078400*x^3*y^7 +
  1321653439247389029431300851200*x^3*y^8 +
  456910328062516718799453844800*x^3*y^9 +
  90977825469378207504912768000*x^3*y^10 +
  1481839921149337243248220065600*x^4*y^6 +
  1419925141607387494258928548800*x^4*y^7 +
  225115867392134936310025732800*x^4*y^8 +
  790941348569743765954560000*x^5*y^2 +
  8192825147360925533734272000*x^6*y^9 +
  139449714348384575815680000*x^7*y^6

private theorem weights2_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights2 x y := by unfold weights2; positivity

private def weights3 (x y : ℝ) : ℝ :=
  460184057349669100191744000*x^0*y^4 +
  72062476475311709016336907200*x^1*y^4 +
  273299013512976821677209302400*x^1*y^5 +
  132011236909935629582238302400*x^1*y^6 +
  112966563180449454879154752000*x^1*y^7 +
  18850768807578893088583680000*x^2*y^2 +
  110932801250227757028708480000*x^2*y^3 +
  350517235028465402230176043200*x^2*y^4 +
  765890631293281420749243220800*x^2*y^5 +
  20476592690750033051934720000*x^3*y^2 +
  184522956309623594340437760000*x^3*y^3 +
  305762558302302266653430342400*x^3*y^4 +
  319491379544898996440842636800*x^3*y^5 +
  1186412022854615648931840000*x^4*y^1 +
  12523238019020942960947200000*x^4*y^2 +
  61265634137652521478021120000*x^4*y^3 +
  68726185622078616077846400000*x^4*y^4

private theorem weights3_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights3 x y := by unfold weights3; positivity

private def weights4 (x y : ℝ) : ℝ :=
  2988000650152365338050560000*x^3*y^1 +
  1977353371424359414886400000*x^4*y^1 +
  229941308081158605195264000*x^4*y^9

private theorem weights4_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights4 x y := by unfold weights4; positivity

private def weights5 (x y : ℝ) : ℝ :=
  1294267661295944344289280000*x^0*y^3 +
  9913924465024931207176320000*x^1*y^2 +
  32652831419977322682928800000*x^1*y^3 +
  1098529650791310786048000000*x^2*y^0 +
  1486324242923237094817440000*x^2*y^5 +
  3515294882532194515353600000*x^3*y^2 +
  21944325144286632862494720000*x^3*y^3 +
  775330369102116608901120000*x^3*y^6 +
  312470656225083956920320000*x^4*y^6

private theorem weights5_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights5 x y := by unfold weights5; positivity

private def weights6 (x y : ℝ) : ℝ :=
  855654731634540983169024000*x^0*y^5 +
  1136079391581995591098368000*x^0*y^6 +
  395470674284871882977280000*x^0*y^7 +
  28739069531299081269718603200*x^1*y^4 +
  27076556726395003683247392000*x^1*y^5 +
  11781080929556722410891264000*x^1*y^6 +
  1186412022854615648931840000*x^1*y^7 +
  173857164699151946428416000*x^2*y^6 +
  1186412022854615648931840000*x^2*y^7 +
  395470674284871882977280000*x^3*y^7

private theorem weights6_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights6 x y := by unfold weights6; positivity

private def weights7 (x y : ℝ) : ℝ :=
  1186412022854615648931840000*x^0*y^0 +
  3559236068563846946795520000*x^0*y^1 +
  4745648091418462595727360000*x^0*y^2 +
  3451380430122518251438080000*x^0*y^3 +
  5687587333806066535182336000*x^0*y^4 +
  2372824045709231297863680000*x^1*y^0 +
  5932060114273078244659200000*x^1*y^1 +
  5113961157800200345960320000*x^1*y^2 +
  6553080550031261997310560000*x^1*y^3 +
  87882372063304862883840000*x^2*y^0 +
  1010647278728005923164160000*x^2*y^1 +
  10415970991067740315176960000*x^2*y^3 +
  2666043252814846267883520000*x^2*y^4 +
  527294232379829177303040000*x^3*y^1 +
  1933412185392706983444480000*x^3*y^2 +
  2519294665814739402670080000*x^3*y^3 +
  1269412040914403574988800000*x^3*y^4

private theorem weights7_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<weights7 x y := by unfold weights7; positivity

private theorem certificate_identity (x y : ℝ) :
    395470674284871882977280000*(1+x)^3*(1+y)^4*lift_target x y =
      (weights0 x y) +
      (weights1 x y)*(lift_m0 x y) +
      (weights2 x y)*(lift_m1 x y) +
      (weights3 x y)*(lift_gap x y)*(1+y)^1 +
      (weights4 x y)*(lift_m0 x y)*(lift_m1 x y)*(1+x)^1 +
      (weights5 x y)*(lift_m0 x y)*(lift_gap x y)*(1+x)^1*(1+y)^1 +
      (weights6 x y)*(lift_m1 x y)*(lift_gap x y)*(1+x)^1*(1+y)^1 +
      (weights7 x y)*(lift_gap x y)*(lift_gap x y)*(1+y)^1 := by
  unfold weights0 weights1 weights2 weights3 weights4 weights5 weights6 weights7 lift_target lift_m0 lift_m1 lift_gap
  ring

/-- The 111 positive rational entries certify the normalized third coefficient. -/
theorem third_weight_sum_positive {r c : ℝ} (hr : 0<r) (hr1 : r<1) (hc : 0<c) (hc1 : c<1)
    (m0 : 0<1-r-4*r*c^2) (m1 : 0<r+4*c^2-1) (gap : 0<gapNumerator r c) :
    0<normalizedTarget r c := by
  let x := r/(1-r)
  let y := c/(1-c)
  have hx : 0<x := div_pos hr (sub_pos.mpr hr1)
  have hy : 0<y := div_pos hc (sub_pos.mpr hc1)
  have undo {u : ℝ} (hu : u<1) : u/(1-u)/(1+u/(1-u))=u := by
    have d := (sub_pos.mpr hu).ne'
    rw [show 1+u/(1-u)=1/(1-u) by field_simp [d];ring]
    field_simp [d]
  have X : x/(1+x)=r := undo hr1
  have Y : y/(1+y)=c := undo hc1

  have p_m0 : 0<lift_m0 x y := by rw [lift_m0_eq hx hy,X,Y];positivity

  have p_m1 : 0<lift_m1 x y := by rw [lift_m1_eq hx hy,X,Y];positivity

  have p_gap : 0<lift_gap x y := by rw [lift_gap_eq hx hy,X,Y];positivity

  have W0 := weights0_pos hx hy

  have W1 := weights1_pos hx hy

  have W2 := weights2_pos hx hy

  have W3 := weights3_pos hx hy

  have W4 := weights4_pos hx hy

  have W5 := weights5_pos hx hy

  have W6 := weights6_pos hx hy

  have W7 := weights7_pos hx hy

  have H := certificate_identity x y
  have positive : 0<395470674284871882977280000*(1+x)^3*(1+y)^4*lift_target x y := by rw [H];positivity
  have V := pos_of_mul_pos_right positive (by positivity)
  rw [lift_target_eq hx hy,X,Y] at V
  exact pos_of_mul_pos_right V (by positivity)

end SE2Fold.RightFace.ThirdControl
