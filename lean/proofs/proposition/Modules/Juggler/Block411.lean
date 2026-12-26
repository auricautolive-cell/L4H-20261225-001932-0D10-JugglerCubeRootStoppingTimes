import Juggler.Descent

namespace Juggler.Block411

private theorem checked1 : oddBlock 11 3366913 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3368961 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3371009 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3373057 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3366913 ≤ i) (hi : i < 3375105) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3371009
  ·
    by_cases cut1_2 : i < 3368961
    ·
      exact oddBlockSound 11 3366913 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3368961 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3373057
    ·
      exact oddBlockSound 11 3371009 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3373057 checked4 i (by omega) (by omega)

end Juggler.Block411
