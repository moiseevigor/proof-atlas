import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace SE2Inverse.CriticalExamples
open Set

/-- Only continuity, opposite endpoint signs and a strict derivative sign enter here. -/
theorem bracket_zero {f : ℝ → ℝ} {a b : ℝ} (ab : a < b) (cont : ContinuousOn f (Icc a b))
    (signs : (f a < 0 ∧ 0 < f b ∧ ∀ x ∈ Ioo a b, 0 < deriv f x) ∨
      (0 < f a ∧ f b < 0 ∧ ∀ x ∈ Ioo a b, deriv f x < 0)) :
    ∃! x, x ∈ Ioo a b ∧ f x = 0 := by
  have finish (root : ∃ x ∈ Icc a b, f x = 0) (inj : InjOn f (Icc a b))
      (left : f a ≠ 0) (right : f b ≠ 0) : ∃! x, x ∈ Ioo a b ∧ f x = 0 := by
    obtain ⟨x, hx, zero⟩ := root
    have ax := lt_of_le_of_ne hx.1 (fun h => left (h.symm ▸ zero))
    have xb := lt_of_le_of_ne hx.2 (fun h => right (h ▸ zero))
    exact ⟨x, ⟨⟨ax, xb⟩, zero⟩, fun y hy => inj (Ioo_subset_Icc_self hy.1) hx (hy.2.trans zero.symm)⟩
  rcases signs with ⟨lo, hi, rate⟩ | ⟨lo, hi, rate⟩
  · apply finish (intermediate_value_Icc ab.le cont ⟨lo.le, hi.le⟩) _ lo.ne hi.ne'
    apply (strictMonoOn_of_deriv_pos (convex_Icc a b) cont _).injOn
    simpa only [interior_Icc] using rate
  · apply finish (intermediate_value_Icc' ab.le cont ⟨hi.le, lo.le⟩) _ lo.ne' hi.ne
    apply (strictAntiOn_of_deriv_neg (convex_Icc a b) cont _).injOn
    simpa only [interior_Icc] using rate

def lowLo : ℝ := 97563304426967701622/10000000000000000000000
def lowHi : ℝ := 97563304426967701623/10000000000000000000000

/-- The analytical inputs are the indicated E136 enclosures and continuity. -/
theorem low_critical_zero (f k v : ℝ → ℝ)
    (cont : ContinuousOn f (Icc lowLo lowHi))
    (left : f lowLo ≤ -22266141141994866139960560146895085491518603692913013977406847249760890711257938605706745253707748731/41315998049390537434494706752048189989275292685267576205290549704650361952269459114074325652482205302974450751563959894016)
    (right : 5973342677181302033422382003053314200236273139268098781949205160459809524457576601911635973835383399/41315998049390537434494706752048189989275292685267576205290549704650361952269459114074325652482205302974450751563959894016 ≤ f lowHi)
    (rate : ∀ x ∈ Ioo lowLo lowHi, 891080990742777107288556000767324629145097687302541210868613783382185603077293153508939491491/130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064 ≤ deriv f x)
    (curvature : ∀ x ∈ Ioo lowLo lowHi, k x ≤ -250418918610310019897671496556516553477228047519382448822661215239674279335811529355550515488019/2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053824)
    (height : ∀ x ∈ Ioo lowLo lowHi, 21899645472833710121737789611789397457922814015389151773796197684615587589885560397574547517158658457704787560173387/9850501549098619803069760025035903451269934817616361666987073351061430442874302652853566563721228910201656997576704 ≤ v x) :
    ∃ x ∈ Ioo lowLo lowHi, f x = 0 ∧
      (∀ y ∈ Ioo lowLo lowHi, f y = 0 → y = x) ∧ k x < 0 ∧ 1 < v x := by
  have ab : lowLo < lowHi := by norm_num [lowLo, lowHi]
  obtain ⟨x, ⟨hx, zero⟩, unique⟩ := bracket_zero ab cont (Or.inl
    ⟨lt_of_le_of_lt (left) (by norm_num), lt_of_lt_of_le (by norm_num) (right),
     fun y hy => lt_of_lt_of_le (by norm_num) (rate y hy)⟩)
  exact ⟨x, hx, zero, fun y hy eqn => unique y ⟨hy, eqn⟩,
    lt_of_le_of_lt (curvature x hx) (by norm_num), lt_of_lt_of_le (by norm_num) (height x hx)⟩

def middleLo : ℝ := 74222693418376774839/100000000000000000000
def middleHi : ℝ := 74222693418376774840/100000000000000000000

/-- The analytical inputs are the indicated E136 enclosures and continuity. -/
theorem middle_critical_zero (f k v : ℝ → ℝ)
    (cont : ContinuousOn f (Icc middleLo middleHi))
    (left : 143205321109507344547174176780545047728735524074707207975103495709722153357473824098625232289593589/645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873344 ≤ f middleLo)
    (right : f middleHi ≤ -7043281962632157327477622977031495222857137783199734858291229753110861344816217084739797573640228049/645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873344)
    (rate : ∀ x ∈ Ioo middleLo middleHi, deriv f x ≤ -540651213074849889128186009737440574390570942072687034995146665834097752890283666193/485667223056432267729865476705879726660601709763034880312953102434726071301302124544)
    (curvature : ∀ x ∈ Ioo middleLo middleHi, 89451345925063627444682198410183823117200042222241615240979201335476627971555/14821387422376473014217086081112052205218558037201992197050570753012880593911808 ≤ k x)
    (height : ∀ x ∈ Ioo middleLo middleHi, 10928212620125091405746338063479608571376637030048412486194801132823129053666545978225120619930075382425067963832299/307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174272 ≤ v x) :
    ∃ x ∈ Ioo middleLo middleHi, f x = 0 ∧
      (∀ y ∈ Ioo middleLo middleHi, f y = 0 → y = x) ∧ 0 < k x ∧ 1 < v x := by
  have ab : middleLo < middleHi := by norm_num [middleLo, middleHi]
  obtain ⟨x, ⟨hx, zero⟩, unique⟩ := bracket_zero ab cont (Or.inr
    ⟨lt_of_lt_of_le (by norm_num) (left), lt_of_le_of_lt (right) (by norm_num),
     fun y hy => lt_of_le_of_lt (rate y hy) (by norm_num)⟩)
  exact ⟨x, hx, zero, fun y hy eqn => unique y ⟨hy, eqn⟩,
    lt_of_lt_of_le (by norm_num) (curvature x hx), lt_of_lt_of_le (by norm_num) (height x hx)⟩

def highLo : ℝ := 87334017356145181518/100000000000000000000
def highHi : ℝ := 87334017356145181519/100000000000000000000

/-- The analytical inputs are the indicated E136 enclosures and continuity. -/
theorem high_critical_zero (f k v : ℝ → ℝ)
    (cont : ContinuousOn f (Icc highLo highHi))
    (left : f highLo ≤ -275379634144399484762553542633561606480475426470820828503458023171702963161981676760757268190061707/40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179584)
    (right : 1255507676284718056661638634388111753997924706236907626306393675227370369592903651594959197985278503/80695308690215893426747474125094121072803306025913234775958104891895238188026287332176417290004307232371974124148359168 ≤ f highHi)
    (rate : ∀ x ∈ Ioo highLo highHi, 1087107373784676716895667198063019054923629696798029836596924612436328631890425459029/485667223056432267729865476705879726660601709763034880312953102434726071301302124544 ≤ deriv f x)
    (curvature : ∀ x ∈ Ioo highLo highHi, k x ≤ -3567030920072846436739108246052653230289245627238464915638467534010296170927/1852673427797059126777135760139006525652319754650249024631321344126610074238976)
    (height : ∀ x ∈ Ioo highLo highHi, 17144632256070536220298239149082493845538874166117824053773404789554022054388276974506812491616305467346873299317235/307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174272 ≤ v x) :
    ∃ x ∈ Ioo highLo highHi, f x = 0 ∧
      (∀ y ∈ Ioo highLo highHi, f y = 0 → y = x) ∧ k x < 0 ∧ 1 < v x := by
  have ab : highLo < highHi := by norm_num [highLo, highHi]
  obtain ⟨x, ⟨hx, zero⟩, unique⟩ := bracket_zero ab cont (Or.inl
    ⟨lt_of_le_of_lt (left) (by norm_num), lt_of_lt_of_le (by norm_num) (right),
     fun y hy => lt_of_lt_of_le (by norm_num) (rate y hy)⟩)
  exact ⟨x, hx, zero, fun y hy eqn => unique y ⟨hy, eqn⟩,
    lt_of_le_of_lt (curvature x hx) (by norm_num), lt_of_lt_of_le (by norm_num) (height x hx)⟩

theorem critical_brackets_separated : lowHi < middleLo ∧ middleHi < highLo := by
  norm_num [lowHi, middleLo, middleHi, highLo]

/-- The critical-target modulus is interior throughout the physical parameter interval. -/
theorem critical_modulus_interior {t w : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hw : 0 < w) :
    (t^2+w^2)^2 / ((1+w^2)*(t^4+w^2)) ∈ Ioo (0:ℝ) 1 := by
  have tpos := ht.1
  have gap : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by positivity)]
  have strict := mul_pos (sq_pos_of_pos hw) (sq_pos_of_pos gap)
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    nlinarith only [strict]

theorem critical_roots_ordered {x y z : ℝ} (hx : x ∈ Ioo lowLo lowHi)
    (hy : y ∈ Ioo middleLo middleHi) (hz : z ∈ Ioo highLo highHi) :
    x < y ∧ y < z := by
  exact ⟨hx.2.trans (critical_brackets_separated.1.trans hy.1),
    hy.2.trans (critical_brackets_separated.2.trans hz.1)⟩

end SE2Inverse.CriticalExamples
