import Juggler.Descent

namespace Juggler.Block036

private theorem checked1 : oddBlock 11 294913 = true := by decide +kernel
private theorem checked2 : oddBlock 11 296961 = true := by decide +kernel
private theorem checked3 : oddBlock 11 299009 = true := by decide +kernel
private theorem checked4 : oddBlock 11 301057 = true := by decide +kernel

theorem covered (i : Nat) (lo : 294913 ≤ i) (hi : i < 303105) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 299009
  ·
    by_cases cut1_2 : i < 296961
    ·
      exact oddBlockSound 11 294913 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 296961 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 301057
    ·
      exact oddBlockSound 11 299009 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 301057 checked4 i (by omega) (by omega)

end Juggler.Block036
