import Juggler.Descent

namespace Juggler.Block050

private theorem checked1 : oddBlock 11 409601 = true := by decide +kernel
private theorem checked2 : oddBlock 11 411649 = true := by decide +kernel
private theorem checked3 : oddBlock 11 413697 = true := by decide +kernel
private theorem checked4 : oddBlock 11 415745 = true := by decide +kernel

theorem covered (i : Nat) (lo : 409601 ≤ i) (hi : i < 417793) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 413697
  ·
    by_cases cut1_2 : i < 411649
    ·
      exact oddBlockSound 11 409601 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 411649 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 415745
    ·
      exact oddBlockSound 11 413697 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 415745 checked4 i (by omega) (by omega)

end Juggler.Block050
