import Juggler.Descent

namespace Juggler.Block174

private theorem checked1 : oddBlock 11 1425409 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1427457 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1429505 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1431553 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1425409 ≤ i) (hi : i < 1433601) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1429505
  ·
    by_cases cut1_2 : i < 1427457
    ·
      exact oddBlockSound 11 1425409 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1427457 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1431553
    ·
      exact oddBlockSound 11 1429505 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1431553 checked4 i (by omega) (by omega)

end Juggler.Block174
