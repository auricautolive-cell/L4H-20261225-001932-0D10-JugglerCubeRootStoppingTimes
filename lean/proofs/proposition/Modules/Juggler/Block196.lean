import Juggler.Descent

namespace Juggler.Block196

private theorem checked1 : oddBlock 11 1605633 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1607681 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1609729 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1611777 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1605633 ≤ i) (hi : i < 1613825) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1609729
  ·
    by_cases cut1_2 : i < 1607681
    ·
      exact oddBlockSound 11 1605633 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1607681 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1611777
    ·
      exact oddBlockSound 11 1609729 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1611777 checked4 i (by omega) (by omega)

end Juggler.Block196
