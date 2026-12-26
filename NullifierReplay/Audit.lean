import NullifierReplay.Contract
import NullifierReplay.Nullifier
import NullifierReplay.Freshness
/-! Prints the axioms behind each headline theorem during the build. -/
open NullifierReplay
#print axioms Contract.no_replay
#print axioms Contract.accepted_was_issued_to_sender
#print axioms Contract.cross_deployment_replay
#print axioms Contract.fixed_blocks_cross_deployment
#print axioms Contract.no_renewal
#print axioms Contract.compromised_attestor
#print axioms Nullifier.v62_unbounded_sybil
#print axioms Nullifier.fixed_sybil_bound
#print axioms Nullifier.fixed_no_false_rejection
#print axioms Freshness.offline_accepts_forged_and_expired
#print axioms Freshness.window_only_replayable
#print axioms Freshness.challenge_single_use
#print axioms Freshness.accepted_is_signed_and_fresh
#print axioms Freshness.honest_accepted
