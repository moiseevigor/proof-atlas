// What the reader uses when a project brings no guides of its own: the same names as guides.js, doing nothing.
const nothing=()=>{},empty=()=>'',none=()=>null,no=async()=>null,position=()=>({})
export const clauseScope=nothing,rankGuide=empty,rankStep=none,rankNote=nothing,kernelGuide=no,rotationGuide=no,rotationNote=nothing
export const stepTargets=()=>[],stepGuides=[],stepLocation=none,proofSteps=none,stepGuide=empty,stepContext=nothing,restoreStep=nothing
export const marginGuide=nothing,marginContext=nothing,guideSearch=(input,host,index,open,proofs)=>{input.oninput=proofs;proofs()}
export const attachInversionReviews=no,inversionPositions=()=>[],inversionLocation=none,reviewInversionUse=nothing
export const clockGuide=no,clockNote=nothing,clockPosition=position,windingGuide=no,windingPosition=position,windingNote=nothing
export const incidenceGuide=empty,premise=position,premisePositions=none,explainPremise=nothing,incidenceLocation=none,guideLinks=none,showLinks=nothing
export const branches=nothing,branchButton='',extrema=nothing,extremaButton='',roots=nothing,rootButton='',continuity=nothing,continuityButton=''
export const foldSign=nothing,foldBranchLabel=empty,foldGuide=no,slopeGuide=no,slopeNote=nothing,slopePosition=position
export const crossingClauses=[],crossingUse=nothing,crossingStep=empty,attachCrossing=nothing,crossingContext=none
export const cutConverse=()=>document.createElement('span')
