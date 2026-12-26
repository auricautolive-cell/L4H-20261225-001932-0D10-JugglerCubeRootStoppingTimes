import Juggler.Descent

namespace Juggler.Block143

private theorem checked1 : oddBlock 11 1171457 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1173505 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1175553 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1177601 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1171457 ≤ i) (hi : i < 1179649) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1175553
  ·
    by_cases cut1_2 : i < 1173505
    ·
      exact oddBlockSound 11 1171457 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1173505 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1177601
    ·
      exact oddBlockSound 11 1175553 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1177601 checked4 i (by omega) (by omega)

end Juggler.Block143
