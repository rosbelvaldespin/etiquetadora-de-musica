from kivy.app import App
from kivy.uix.label import Label

class EtiquetadoraApp(App):
    def build(self):
        return Label(text="Etiquetadora de Musica lista")

if __name__ == "__main__":
    EtiquetadoraApp().run()
