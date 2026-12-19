module

public import NinthRules
public import NinthTriples
public import NinthExample
public import NinthRecovery
public import NinthGeneral

@[expose] public section

/-! Public roots for the Missing Ninth audit. -/
#print axioms Ninth.rules_iff
#print axioms Ninth.roundTrip
#print axioms Ninth.uLabel
#print axioms Ninth.unordered
#print axioms Ninth.score_identity
#print axioms Ninth.defectFormula
#print axioms Ninth.minimumEight
#print axioms Ninth.rigidityEight
#print axioms Ninth.puncturedBoard
#print axioms Ninth.gapEight
#print axioms Ninth.minimumNine
#print axioms Ninth.rigidityNine
#print axioms Ninth.fullBoard
#print axioms Ninth.attachLegal
#print axioms Ninth.classify
#print axioms Ninth.extensionScore
#print axioms Ninth.spectrum
#print axioms Ninth.uniqueCompletion
#print axioms Ninth.sharpGap
#print axioms Ninth.eraseOpt
#print axioms Ninth.deletionBijection
#print axioms Ninth.realized
#print axioms Ninth.globalGap
#print axioms Ninth.runnerUp
#print axioms Ninth.eraseTen
#print axioms Ninth.recoverAt
#print axioms Ninth.uniqueRecovery
#print axioms Ninth.multipleGap
