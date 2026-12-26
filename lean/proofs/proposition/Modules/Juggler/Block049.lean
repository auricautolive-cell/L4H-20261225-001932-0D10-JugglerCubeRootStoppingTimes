import Juggler.Descent

namespace Juggler.Block049

private theorem checked1 : oddBlock 11 401409 = true := by decide +kernel
private theorem checked2 : oddBlock 11 403457 = true := by decide +kernel
private theorem checked3 : oddBlock 11 405505 = true := by decide +kernel
private theorem checked4 : oddBlock 11 407553 = true := by decide +kernel

theorem covered (i : Nat) (lo : 401409 ≤ i) (hi : i < 409601) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 405505
  ·
    by_cases cut1_2 : i < 403457
    ·
      exact oddBlockSound 11 401409 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 403457 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 407553
    ·
      exact oddBlockSound 11 405505 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 407553 checked4 i (by omega) (by omega)

end Juggler.Block049
