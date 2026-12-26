import Juggler.Descent

namespace Juggler.Block046

private theorem checked1 : oddBlock 11 376833 = true := by decide +kernel
private theorem checked2 : oddBlock 11 378881 = true := by decide +kernel
private theorem checked3 : oddBlock 11 380929 = true := by decide +kernel
private theorem checked4 : oddBlock 11 382977 = true := by decide +kernel

theorem covered (i : Nat) (lo : 376833 ≤ i) (hi : i < 385025) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 380929
  ·
    by_cases cut1_2 : i < 378881
    ·
      exact oddBlockSound 11 376833 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 378881 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 382977
    ·
      exact oddBlockSound 11 380929 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 382977 checked4 i (by omega) (by omega)

end Juggler.Block046
