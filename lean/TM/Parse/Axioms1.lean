/-
TM.Parse.Axioms1: the axioms of the first finished part of lemma (P): the block conditions of layers 1-7 (kernel checks), the
table conditions of the file's input rows, the exact norm at a MARK row, and the rejection of a planted wrong veto exponent.
-/
import TM.Parse.Chk.L01
import TM.Parse.Chk.L02
import TM.Parse.Chk.L03
import TM.Parse.Chk.L04
import TM.Parse.Chk.L05
import TM.Parse.Chk.L06
import TM.Parse.Chk.L07
import TM.Parse.TableFile
import TM.Parse.Norm16
import TM.Parse.Test.BlockPlanted

#print axioms TM.Parse.fastChk_sound
#print axioms TM.Parse.Chk.L01.block_ok
#print axioms TM.Parse.Chk.L02.block_ok
#print axioms TM.Parse.Chk.L03.block_ok
#print axioms TM.Parse.Chk.L04.block_ok
#print axioms TM.Parse.Chk.L05.block_ok
#print axioms TM.Parse.Chk.L06.block_ok
#print axioms TM.Parse.Chk.L07.block_ok
#print axioms TM.Parse.tableOK_file
#print axioms TM.Parse.norm16
#print axioms TM.Parse.Test.planted_fast
#print axioms TM.Parse.Test.planted_joint
