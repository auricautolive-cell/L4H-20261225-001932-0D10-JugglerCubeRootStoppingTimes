import Juggler.Descent

namespace Juggler.Block005

private theorem checked1 : oddBlock 11 40961 = true := by decide +kernel
private theorem checked2 : oddBlock 11 43009 = true := by decide +kernel
private theorem checked3 : oddBlock 11 45057 = true := by decide +kernel
private theorem checked4 : oddBlock 11 47105 = true := by decide +kernel

theorem covered (i : Nat) (lo : 40961 ≤ i) (hi : i < 49153) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 45057
  ·
    by_cases cut1_2 : i < 43009
    ·
      exact oddBlockSound 11 40961 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 43009 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 47105
    ·
      exact oddBlockSound 11 45057 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 47105 checked4 i (by omega) (by omega)

end Juggler.Block005
