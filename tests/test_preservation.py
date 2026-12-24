"""Small semantic controls also run in the Python package CI."""
import unittest
from check_sums import parse, source_sum


class Preservation(unittest.TestCase):
    def test_precedence(self):
        self.assertIsNone(parse('((−(x) ^ 2) + (x ^ 2))'))
        self.assertEqual(parse('(((−(x)) ^ 2) + (x ^ 2))'),parse('2*x^2'))

    def test_balanced_relabel(self):
        x = {'op':'var','label':'x','binder':'value'}
        terms = [{'text':'x','tree':x},
                 {'text':'−(x)','tree':{'op':'Neg.neg','args':[x]}}]
        self.assertTrue(source_sum(terms))
        self.assertFalse(source_sum([dict(t,text=t['text'].replace('x','y')) for t in terms]))
        terms[1]['tree']['args'] = [dict(x,binder='value/body')]
        with self.assertRaises(ValueError):
            source_sum(terms)
