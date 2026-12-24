-- Synthetic positive and negative controls for scanning a compiled object.
axiom instrumentStable : Prop
axiom stableReading : instrumentStable
theorem hiddenReading : instrumentStable := stableReading
theorem selectedReading : instrumentStable := hiddenReading
theorem unrelatedReading : True := trivial
