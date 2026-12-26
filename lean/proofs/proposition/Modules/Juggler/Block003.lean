import Juggler.Descent

namespace Juggler.Block003

private theorem checked1 : oddBlock 11 24577 = true := by decide +kernel
private theorem checked2 : oddBlock 11 26625 = true := by decide +kernel
private theorem checked3 : oddBlock 11 28673 = true := by decide +kernel
private theorem checked4 : oddBlock 11 30721 = true := by decide +kernel

theorem covered (i : Nat) (lo : 24577 ≤ i) (hi : i < 32769) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 28673
  ·
    by_cases cut1_2 : i < 26625
    ·
      exact oddBlockSound 11 24577 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 26625 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 30721
    ·
      exact oddBlockSound 11 28673 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 30721 checked4 i (by omega) (by omega)

end Juggler.Block003
