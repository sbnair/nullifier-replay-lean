import NullifierReplay.Contract
import NullifierReplay.Nullifier
import NullifierReplay.Freshness

/-! Concrete scenarios, checked at build time. -/
namespace NullifierReplay.Examples
open Contract

def r : Receipt := ⟨77, 1000⟩
def siteA : Env := ⟨1, 900, 1, 0xA⟩
def siteB : Env := { siteA with self := 0xB }

/-- The attestor signs exactly one message, intended for site A. -/
def issuedV62 : Msg → Bool := fun m => m == digestV62 siteA r
def issuedFixed : Msg → Bool := fun m => m == digestFixed siteA r

def accepted (x : Except Err Storage) : Bool := match x with | .ok _ => true | .error _ => false

-- One signature, two deployments: both accept today.
example : accepted (verify digestV62 issuedV62 [] siteA r) = true := by decide
example : accepted (verify digestV62 issuedV62 [] siteB r) = true := by decide
-- With `address(this)` bound: only the intended one accepts.
example : accepted (verify digestFixed issuedFixed [] siteA r) = true := by decide
example : accepted (verify digestFixed issuedFixed [] siteB r) = false := by decide
-- Second use, another sender, and after expiry: all rejected.
example : accepted (verify digestV62 issuedV62 [77] siteA r) = false := by decide
example : accepted (verify digestV62 issuedV62 [] { siteA with sender := 2 } r) = false := by decide
example : accepted (verify digestV62 issuedV62 [] { siteA with now := 1001 } r) = false := by decide

-- Three enrolled secrets, seven attempts (repeats and an outsider): three accounts.
example : (Nullifier.register (Nullifier.Bound (fun s c => 1000 * c + s) [1, 2, 3] 5) []
    [5001, 5001, 5002, 5009, 5003, 5002, 5001]) = [5001, 5002, 5003] := by decide

-- The README's sample token (ts 1766677000) at 2026-12-26 00:00 UTC: outside the
-- 300 s window even if it were validly signed.
example : Freshness.windowOnly ⟨1766677000, true, true⟩ 1798243200 = false := by decide

end NullifierReplay.Examples
