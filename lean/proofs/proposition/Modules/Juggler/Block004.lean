import Juggler.Descent

namespace Juggler.Block004

private theorem checked1 : oddBlock 11 32769 = true := by decide +kernel
private theorem checked2 : oddBlock 11 34817 = true := by decide +kernel
private theorem checked3 : oddBlock 11 36865 = true := by decide +kernel
private theorem checked4 : oddBlock 11 38913 = true := by decide +kernel

theorem covered (i : Nat) (lo : 32769 ≤ i) (hi : i < 40961) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 36865
  ·
    by_cases cut1_2 : i < 34817
    ·
      exact oddBlockSound 11 32769 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 34817 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 38913
    ·
      exact oddBlockSound 11 36865 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 38913 checked4 i (by omega) (by omega)

end Juggler.Block004
